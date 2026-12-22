/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.GelfandDuality
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.MeasureTheory.Function.Lp.Translation

import PaperLib.Analysis.BanachAlgebra.ExponentialLogarithm
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.MeasureTheory.Function.Lp.Convolution.Basic
import TauCeti.MeasureTheory.Function.Lp.Convolution.Complexification
import TauCeti.MeasureTheory.Function.Lp.Convolution.Decay
import TauCeti.MeasureTheory.Function.Lp.Convolution.DilationAverage
import TauCeti.MeasureTheory.Function.Lp.Convolution.SelfAdjoint

/-!
# Unital $L^1(\mathbb{R})$ Convolution Algebra, Gelfand Spectrum, and Cayley--Fourier Logarithms

This module constructs the unitalized complex Banach convolution algebra `MeasureTheory.UnitalL1`
($\mathbb{C} \oplus L^1(\mathbb{R}, \mathbb{C})$ with norm `‖x.scalar‖ + ‖x.func‖` and unit
`⟨1, 0⟩`), identifies its Gelfand character space with `OnePoint ℝ` via `UnitalL1.augChar` and
`UnitalL1.fourierChar`, proves Stone--Weierstrass density of Gelfand transforms and Banach-algebra
logarithms from continuous Gelfand logarithms, and establishes the even-Cayley plus
real-$L^1$-logarithm factorization `UnitalL1.exists_even_cayley_and_l1_log` under standard Lean
axioms.

## Main declarations

* `MeasureTheory.UnitalL1`, `MeasureTheory.UnitalL1.convL1`,
  `MeasureTheory.UnitalL1.withLpLinearIsometryEquiv`: unitalized Banach convolution algebra.
* `MeasureTheory.UnitalL1.augHom`, `MeasureTheory.UnitalL1.fourierHom`,
  `MeasureTheory.UnitalL1.charHomeo`, `MeasureTheory.UnitalL1.spectrum_eq`: Gelfand characters,
  `OnePoint ℝ ≃ₜ characterSpace ℂ UnitalL1`, and Gelfand spectrum formula.
* `MeasureTheory.UnitalL1.conjReflect`, `MeasureTheory.UnitalL1.gelfandStarSubalgebra`,
  `MeasureTheory.UnitalL1.exists_exp_eq_of_continuous_log`: conjugate-reflection involution,
  Stone--Weierstrass density, and Banach-algebra logarithm existence.
* `MeasureTheory.UnitalL1.cayleyElem`, `MeasureTheory.UnitalL1.cayleyInv`,
  `MeasureTheory.UnitalL1.cayleyUnit`, `MeasureTheory.UnitalL1.exists_even_cayley_and_l1_log`,
  `MeasureTheory.UnitalL1.exists_nontrivial_l1_log_two_sub_laplace`,
  `MeasureTheory.UnitalL1.not_exists_even_cayley_and_l1_log_cayley`: rational Cayley unit,
  even-Cayley real-$L^1$-logarithm factorization, and positive/negative sharpness witnesses.

## References

* Alexey Khartov, *Denseness in total variation and the class of rational-infinitely divisible
  distributions*, arXiv:2510.24219 (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Set Topology
open scoped ENNReal ComplexConjugate OnePoint Convolution Real

namespace MeasureTheory

/-- An element of the unitalized convolution algebra $\mathbb{C} \oplus L^1(\mathbb{R}, \mathbb{C})$
consisting of a complex scalar multiple of the formal identity and an $L^1(\mathbb{R})$ kernel. -/
@[ext]
structure UnitalL1 where
  /-- Scalar augmentation component in `ℂ`. -/
  scalar : ℂ
  /-- Integrable function component in `Lp ℂ 1 (volume : Measure ℝ)`. -/
  func : Lp ℂ 1 (volume : Measure ℝ)

namespace UnitalL1

attribute [local instance] TauCeti.normedAlgebraRatOfReal

private abbrev μ₀ : Measure ℝ := volume

private abbrev L1C := Lp ℂ 1 (volume : Measure ℝ)

/-! ### Complex $L^1(\mathbb{R})$ Bochner convolution -/

private theorem translateLp_smul_complex (h : ℝ) (c : ℂ) (f : L1C) :
    μ₀.translateLp 1 h (c • f) = c • μ₀.translateLp 1 h f := by
  let L : ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℂ c
  have hL (g : L1C) : L.compLpL 1 μ₀ g = c • g := by
    apply Lp.ext; filter_upwards [L.coeFn_compLpL g, Lp.coeFn_smul c g] with x hx₁ hx₂
    rw [hx₁, hx₂]; rfl
  rw [← hL, ← hL]; exact (L.compLpL_translateLp h f).symm

private theorem integrable_smul_translateLp_complex (f g : L1C) :
    Integrable (fun y : ℝ ↦ f y • μ₀.translateLp 1 (-y) g) μ₀ := by
  have hf := L1.integrable_coeFn f
  have hcont := (Measure.continuous_translateLp ENNReal.one_ne_top g).comp continuous_neg
  exact (hf.norm.mul_const ‖g‖).mono' (hf.aestronglyMeasurable.smul hcont.aestronglyMeasurable)
    (ae_of_all _ fun _ ↦ by rw [norm_smul, LinearIsometryEquiv.norm_map])

private theorem norm_integral_smul_translateLp_le (f g : L1C) :
    ‖∫ y : ℝ, f y • μ₀.translateLp 1 (-y) g‖ ≤ ‖f‖ * ‖g‖ := by
  rw [L1.norm_eq_integral_norm f, ← integral_mul_const]
  exact norm_integral_le_of_norm_le ((L1.integrable_coeFn f).norm.mul_const _)
    (ae_of_all _ fun _ ↦ by rw [norm_smul, LinearIsometryEquiv.norm_map])

/-- Continuous complex-bilinear $L^1(\mathbb{R})$ convolution sending `(f, g)` to the Bochner
integral `∫ y : ℝ, f y • volume.translateLp 1 (-y) g`. -/
def convL1 :
    Lp ℂ 1 (volume : Measure ℝ) →L[ℂ]
      Lp ℂ 1 (volume : Measure ℝ) →L[ℂ] Lp ℂ 1 (volume : Measure ℝ) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ (fun f g ↦ ∫ y : ℝ, f y • μ₀.translateLp 1 (-y) g)
      (fun f₁ f₂ g ↦ by
        rw [← integral_add (integrable_smul_translateLp_complex f₁ g)
          (integrable_smul_translateLp_complex f₂ g)]
        refine integral_congr_ae ?_; filter_upwards [Lp.coeFn_add f₁ f₂] with y hy
        rw [hy, Pi.add_apply, add_smul])
      (fun c f g ↦ by
        rw [← integral_smul]; refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c f] with y hy; rw [hy, Pi.smul_apply, smul_eq_mul, mul_smul])
      (fun f g₁ g₂ ↦ by
        rw [← integral_add (integrable_smul_translateLp_complex f g₁)
          (integrable_smul_translateLp_complex f g₂)]; simp_rw [map_add, smul_add])
      (fun c f g ↦ by rw [← integral_smul]; simp_rw [translateLp_smul_complex, smul_comm c]))
    1 fun f g ↦ by simpa using norm_integral_smul_translateLp_le f g

/-- Defining Bochner integral formula for `UnitalL1.convL1`. -/
@[grind =] theorem convL1_apply (f g : Lp ℂ 1 (volume : Measure ℝ)) :
    convL1 f g = ∫ y : ℝ, f y • (volume : Measure ℝ).translateLp 1 (-y) g := by rfl

/-- Young's $L^1$ inequality `‖convL1 f g‖ ≤ ‖f‖ * ‖g‖`. -/
theorem norm_convL1_le (f g : Lp ℂ 1 (volume : Measure ℝ)) : ‖convL1 f g‖ ≤ ‖f‖ * ‖g‖ :=
  norm_integral_smul_translateLp_le f g

private theorem translateLp_convL1_left (h : ℝ) (f g : L1C) :
    μ₀.translateLp 1 h (convL1 f g) = convL1 (μ₀.translateLp 1 h f) g := by
  have hcomm := (μ₀.translateLp 1 h).toLinearIsometry.integral_comp_comm
    (μ := μ₀) (fun y : ℝ ↦ f y • μ₀.translateLp 1 (-y) g)
  rw [LinearIsometryEquiv.coe_toLinearIsometry] at hcomm
  rw [convL1_apply, ← hcomm, convL1_apply, ← integral_add_right_eq_self (μ := μ₀)
    (fun y : ℝ ↦ (μ₀.translateLp 1 h f) y • μ₀.translateLp 1 (-y) g) (-h)]
  refine integral_congr_ae ?_
  filter_upwards [(measurePreserving_add_right μ₀ (-h)).quasiMeasurePreserving.ae
    (Measure.coeFn_translateLp (mu := μ₀) h f)] with y hy
  simp only [Function.comp_apply] at hy; rw [hy, neg_add_cancel_right, translateLp_smul_complex]
  congr 1; rw [← LinearIsometryEquiv.trans_apply, ← Measure.translateLp_add, neg_add_rev, neg_neg]

private theorem convL1_assoc (f g k : L1C) : convL1 (convL1 f g) k = convL1 f (convL1 g k) := by
  have hint := (convL1.flip k).integral_comp_comm (integrable_smul_translateLp_complex f g)
  simp only [ContinuousLinearMap.flip_apply, map_smul, ← translateLp_convL1_left] at hint
  rw [convL1_apply f g, ← hint, ← convL1_apply]

private theorem convL1_ofReal_comm (u v : Lp ℝ 1 μ₀) :
    convL1 (Complex.ofRealCLM.compLpL 1 μ₀ u) (Complex.ofRealCLM.compLpL 1 μ₀ v) =
      convL1 (Complex.ofRealCLM.compLpL 1 μ₀ v) (Complex.ofRealCLM.compLpL 1 μ₀ u) := by
  have hreal (a b : Lp ℝ 1 μ₀) :
      convL1 (Complex.ofRealCLM.compLpL 1 μ₀ a) (Complex.ofRealCLM.compLpL 1 μ₀ b) =
        Complex.ofRealCLM.compLpL 1 μ₀ (TauCeti.convolutionLp ENNReal.one_ne_top a μ₀ b) := by
    have ha := L1.integrable_coeFn a
    rw [convL1_apply, TauCeti.convolutionLp_apply ENNReal.one_ne_top ha,
      ← (Complex.ofRealCLM.compLpL 1 μ₀).integral_comp_comm
        (TauCeti.integrable_smul_translateLp ENNReal.one_ne_top ha b)]
    refine integral_congr_ae ?_; filter_upwards [Complex.ofRealCLM.coeFn_compLpL a] with y hy
    rw [hy, Complex.ofRealCLM_apply, Complex.coe_smul, map_smul,
      Complex.ofRealCLM.compLpL_translateLp (-y) b]; rfl
  rw [hreal, hreal]; congr 1
  have hae₁ := TauCeti.convolutionLp_ae_eq_convolution ENNReal.one_ne_top
    (L1.integrable_coeFn u) (Lp.memLp v)
  have hae₂ := TauCeti.convolutionLp_ae_eq_convolution ENNReal.one_ne_top
    (L1.integrable_coeFn v) (Lp.memLp u)
  rw [Lp.ext (Lp.memLp v).coeFn_toLp] at hae₁; rw [Lp.ext (Lp.memLp u).coeFn_toLp] at hae₂
  have hflip : (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip =
      ContinuousLinearMap.lsmul ℝ ℝ :=
    ContinuousLinearMap.ext fun x ↦ ContinuousLinearMap.ext fun y ↦ mul_comm y x
  exact Lp.ext (hae₁.trans ((EventuallyEq.of_eq (convolution_symm _ hflip)).trans hae₂.symm))

/-- Commutativity of $L^1(\mathbb{R})$ convolution `convL1 f g = convL1 g f`. -/
theorem convL1_comm (f g : Lp ℂ 1 (volume : Measure ℝ)) : convL1 f g = convL1 g f := by
  let R := Complex.ofRealCLM.compLpL 1 μ₀
  let Re := Complex.reCLM.compLpL 1 μ₀; let Im := Complex.imCLM.compLpL 1 μ₀
  have hdec (h : L1C) : h = R (Re h) + Complex.I • R (Im h) := by
    apply Lp.ext; filter_upwards [Lp.coeFn_add (R (Re h)) (Complex.I • R (Im h)),
      Complex.ofRealCLM.coeFn_compLpL (Re h), Complex.reCLM.coeFn_compLpL h,
      Lp.coeFn_smul Complex.I (R (Im h)), Complex.ofRealCLM.coeFn_compLpL (Im h),
      Complex.imCLM.coeFn_compLpL h] with x ha hr₁ hr₂ his hi₁ hi₂
    dsimp only [R, Re, Im] at ha hr₁ his hi₁
    rw [ha, Pi.add_apply, hr₁, hr₂, his, Pi.smul_apply, hi₁, hi₂]
    simp only [Complex.ofRealCLM_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
    rw [mul_comm Complex.I, Complex.re_add_im]
  rw [hdec f, hdec g]; simp only [map_add, add_apply, map_smul, smul_apply, smul_add, smul_smul]
  dsimp only [R]; rw [convL1_ofReal_comm (Re f) (Re g), convL1_ofReal_comm (Re f) (Im g),
    convL1_ofReal_comm (Im f) (Re g), convL1_ofReal_comm (Im f) (Im g)]; abel

/-! ### Normed commutative Banach algebra instances on `UnitalL1` -/

/-- Equivalence with the $\ell^1$ product `WithLp 1 (ℂ × Lp ℂ 1 (volume : Measure ℝ))`. -/
def toWithLp : UnitalL1 ≃ WithLp 1 (ℂ × Lp ℂ 1 (volume : Measure ℝ)) :=
  ⟨fun x ↦ WithLp.toLp 1 (x.scalar, x.func), fun p ↦ ⟨(WithLp.ofLp p).1, (WithLp.ofLp p).2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

instance instZero : Zero UnitalL1 := ⟨⟨0, 0⟩⟩

instance instOne : One UnitalL1 := ⟨⟨1, 0⟩⟩

instance instAdd : Add UnitalL1 := ⟨fun x y ↦ ⟨x.scalar + y.scalar, x.func + y.func⟩⟩

instance instNeg : Neg UnitalL1 := ⟨fun x ↦ ⟨-x.scalar, -x.func⟩⟩

instance instSub : Sub UnitalL1 := ⟨fun x y ↦ ⟨x.scalar - y.scalar, x.func - y.func⟩⟩

instance instSMul {R : Type*} [SMul R ℂ] [SMul R (Lp ℂ 1 (volume : Measure ℝ))] :
    SMul R UnitalL1 := ⟨fun r x ↦ ⟨r • x.scalar, r • x.func⟩⟩

instance instMul : Mul UnitalL1 :=
  ⟨fun x y ↦ ⟨x.scalar * y.scalar, x.scalar • y.func + y.scalar • x.func + convL1 x.func y.func⟩⟩

/-- Scalar component of `0 : UnitalL1`. -/
@[simp] theorem zero_scalar : (0 : UnitalL1).scalar = 0 := by rfl

/-- Function component of `0 : UnitalL1`. -/
@[simp] theorem zero_func : (0 : UnitalL1).func = 0 := by rfl

/-- Scalar component of `1 : UnitalL1`. -/
@[simp] theorem one_scalar : (1 : UnitalL1).scalar = 1 := by rfl

/-- Function component of `1 : UnitalL1`. -/
@[simp] theorem one_func : (1 : UnitalL1).func = 0 := by rfl

/-- Scalar component of `x + y`. -/
@[simp] theorem add_scalar (x y : UnitalL1) : (x + y).scalar = x.scalar + y.scalar := by rfl

/-- Function component of `x + y`. -/
@[simp] theorem add_func (x y : UnitalL1) : (x + y).func = x.func + y.func := by rfl

/-- Scalar component of `-x`. -/
@[simp] theorem neg_scalar (x : UnitalL1) : (-x).scalar = -x.scalar := by rfl

/-- Function component of `-x`. -/
@[simp] theorem neg_func (x : UnitalL1) : (-x).func = -x.func := by rfl

/-- Scalar component of `x - y`. -/
@[simp] theorem sub_scalar (x y : UnitalL1) : (x - y).scalar = x.scalar - y.scalar := by rfl

/-- Function component of `x - y`. -/
@[simp] theorem sub_func (x y : UnitalL1) : (x - y).func = x.func - y.func := by rfl

/-- Scalar component of `r • x`. -/
@[simp] theorem smul_scalar {R : Type*} [SMul R ℂ] [SMul R (Lp ℂ 1 (volume : Measure ℝ))]
    (r : R) (x : UnitalL1) : (r • x).scalar = r • x.scalar := by rfl

/-- Function component of `r • x`. -/
@[simp] theorem smul_func {R : Type*} [SMul R ℂ] [SMul R (Lp ℂ 1 (volume : Measure ℝ))]
    (r : R) (x : UnitalL1) : (r • x).func = r • x.func := by rfl

/-- Scalar component of `x * y`. -/
@[simp] theorem mul_scalar (x y : UnitalL1) : (x * y).scalar = x.scalar * y.scalar := by rfl

/-- Function component of `x * y`. -/
@[simp] theorem mul_func (x y : UnitalL1) :
    (x * y).func = x.scalar • y.func + y.scalar • x.func + convL1 x.func y.func := by rfl

instance instAddCommGroup : AddCommGroup UnitalL1 where
  add_assoc _ _ _ := UnitalL1.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := UnitalL1.ext (zero_add _) (zero_add _)
  add_zero _ := UnitalL1.ext (add_zero _) (add_zero _)
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := UnitalL1.ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := UnitalL1.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  add_comm _ _ := UnitalL1.ext (add_comm _ _) (add_comm _ _)

instance instModule {R : Type*} [Semiring R] [Module R ℂ]
    [Module R (Lp ℂ 1 (volume : Measure ℝ))] : Module R UnitalL1 where
  one_smul _ := UnitalL1.ext (one_smul R _) (one_smul R _)
  mul_smul r s _ := UnitalL1.ext (mul_smul r s _) (mul_smul r s _)
  smul_zero r := UnitalL1.ext (smul_zero r) (smul_zero r)
  smul_add r _ _ := UnitalL1.ext (smul_add r _ _) (smul_add r _ _)
  add_smul r s _ := UnitalL1.ext (add_smul r s _) (add_smul r s _)
  zero_smul _ := UnitalL1.ext (zero_smul R _) (zero_smul R _)

instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ UnitalL1 where
  smul_assoc r s _ := UnitalL1.ext (smul_assoc r s _) (smul_assoc r s _)

instance instCommRing : CommRing UnitalL1 where
  left_distrib _ _ _ := UnitalL1.ext (mul_add _ _ _) (by
    simp only [mul_func, add_func, add_scalar, smul_add, add_smul, map_add]; abel)
  right_distrib _ _ _ := UnitalL1.ext (add_mul _ _ _) (by
    simp only [mul_func, add_func, add_scalar, smul_add, add_smul, map_add, add_apply]; abel)
  zero_mul _ := UnitalL1.ext (by simp) (by simp); mul_zero _ := UnitalL1.ext (by simp) (by simp)
  mul_assoc x y z := UnitalL1.ext (mul_assoc _ _ _) (by
    simp only [mul_func, mul_scalar, smul_add, mul_smul, map_add, map_smul, add_apply, smul_apply,
      convL1_assoc, smul_comm x.scalar z.scalar y.func, smul_comm y.scalar z.scalar x.func]; abel)
  one_mul _ := UnitalL1.ext (by simp) (by simp); mul_one _ := UnitalL1.ext (by simp) (by simp)
  mul_comm x y := UnitalL1.ext (mul_comm _ _) (by simp only [mul_func, convL1_comm x.func]; abel)

/-- Complex linear equivalence between `UnitalL1` and `WithLp 1 (ℂ × L¹(ℝ, ℂ))`. -/
def toWithLpLinearEquiv : UnitalL1 ≃ₗ[ℂ] WithLp 1 (ℂ × Lp ℂ 1 (volume : Measure ℝ)) :=
  { toWithLp with map_add' := fun _ _ ↦ by rfl, map_smul' := fun _ _ ↦ by rfl }

instance instNormedAddCommGroup : NormedAddCommGroup UnitalL1 :=
  NormedAddCommGroup.induced UnitalL1 (WithLp 1 (ℂ × Lp ℂ 1 (volume : Measure ℝ)))
    toWithLpLinearEquiv toWithLpLinearEquiv.injective

/-- Explicit formula `‖x‖ = ‖x.scalar‖ + ‖x.func‖` for the norm on `UnitalL1`. -/
theorem norm_def (x : UnitalL1) : ‖x‖ = ‖x.scalar‖ + ‖x.func‖ := by
  change ‖WithLp.toLp (1 : ℝ≥0∞) (x.scalar, x.func)‖ = ‖x.scalar‖ + ‖x.func‖
  rw [WithLp.prod_norm_eq_add (by norm_num : 0 < (1 : ℝ≥0∞).toReal)]; simp

instance instNormedCommRing : NormedCommRing UnitalL1 where
  __ := instNormedAddCommGroup; __ := instCommRing; dist_eq := dist_eq_norm_neg_add
  norm_mul_le x y := by
    rw [norm_def, norm_def, norm_def, mul_scalar, mul_func]
    have h₁ := (norm_add_le (x.scalar • y.func + y.scalar • x.func) (convL1 x.func y.func)).trans
      (add_le_add ((norm_add_le _ _).trans (by rw [norm_smul, norm_smul])) (norm_convL1_le _ _))
    linarith [norm_mul x.scalar y.scalar]
  mul_comm := CommRing.mul_comm

instance instNormOneClass : NormOneClass UnitalL1 := ⟨by simp [norm_def]⟩

instance instNormedAlgebra : NormedAlgebra ℂ UnitalL1 :=
  { Algebra.ofModule
      (fun c _ _ ↦ UnitalL1.ext (by simp [mul_assoc]) (by
        simp only [mul_func, smul_scalar, smul_func, smul_eq_mul, smul_add, smul_smul,
          mul_comm c, map_smul, smul_apply]))
      (fun c _ _ ↦ UnitalL1.ext (by simp [mul_left_comm]) (by
        simp only [mul_func, smul_scalar, smul_func, smul_eq_mul, smul_add, smul_smul,
          mul_comm c, map_smul])) with
    norm_smul_le := fun c x ↦ by
      rw [norm_def, norm_def, smul_scalar, smul_func, smul_eq_mul, norm_mul, norm_smul]; linarith }

/-- Scalar component of `algebraMap ℂ UnitalL1 c`. -/
@[simp] theorem algebraMap_scalar (c : ℂ) : (algebraMap ℂ UnitalL1 c).scalar = c := by
  simp [Algebra.algebraMap_eq_smul_one]

/-- Function component of `algebraMap ℂ UnitalL1 c`. -/
@[simp] theorem algebraMap_func (c : ℂ) : (algebraMap ℂ UnitalL1 c).func = 0 := by
  simp [Algebra.algebraMap_eq_smul_one]

instance instNormedAlgebraReal : NormedAlgebra ℝ UnitalL1 :=
  NormedAlgebra.restrictScalars ℝ ℂ UnitalL1

/-- Linear isometric equivalence between `UnitalL1` and `WithLp 1 (ℂ × L¹(ℝ, ℂ))`. -/
def withLpLinearIsometryEquiv :
    UnitalL1 ≃ₗᵢ[ℂ] WithLp 1 (ℂ × Lp ℂ 1 (volume : Measure ℝ)) :=
  { toWithLpLinearEquiv with norm_map' := fun _ ↦ rfl }

instance instCompleteSpace : CompleteSpace UnitalL1 :=
  withLpLinearIsometryEquiv.toIsometryEquiv.completeSpace_iff.mpr inferInstance

private abbrev CharSp := WeakDual.characterSpace ℂ UnitalL1

/-! ### Characters, homeomorphism with `OnePoint ℝ`, and Gelfand spectrum -/

/-- Augmentation algebra homomorphism `x ↦ x.scalar` on `UnitalL1`. -/
def augHom : UnitalL1 →ₐ[ℂ] ℂ where
  toFun x := x.scalar
  map_one' := by simp
  map_mul' _ _ := by simp
  map_zero' := by simp
  map_add' _ _ := by simp
  commutes' _ := by simp

/-- Evaluation formula for `UnitalL1.augHom`. -/
@[grind =] theorem augHom_apply (x : UnitalL1) : augHom x = x.scalar := by rfl

private theorem norm_exp_I_mul_mul (t u : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))‖ = 1 := by
  rw [show Complex.I * (t : ℂ) * (u : ℂ) = (((t * u : ℝ) : ℂ)) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (t * u)

private theorem integrable_exp_I_mul {f : ℝ → ℂ} (t : ℝ) (hf : Integrable f μ₀) :
    Integrable (fun u : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) * f u) μ₀ := by
  have hc : Continuous (fun u : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))) := by fun_prop
  exact hf.norm.mono' (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (ae_of_all _ fun _ ↦ by rw [norm_mul, norm_exp_I_mul_mul, one_mul])

private theorem integrable_exp_I_mul_lp (t : ℝ) (f : L1C) :
    Integrable (fun u : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) * f u) μ₀ :=
  integrable_exp_I_mul t (L1.integrable_coeFn f)

private def fourierLpCLM (t : ℝ) : L1C →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    ⟨⟨fun f ↦ ∫ u : ℝ, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) * f u, fun f g ↦ by
        rw [← integral_add (integrable_exp_I_mul_lp t f) (integrable_exp_I_mul_lp t g)]
        refine integral_congr_ae ?_; filter_upwards [Lp.coeFn_add f g] with u hu
        rw [hu, Pi.add_apply, mul_add]⟩, fun c f ↦ by
        simp only [RingHom.id_apply, ← integral_smul]
        refine integral_congr_ae ?_; filter_upwards [Lp.coeFn_smul c f] with u hu
        simp only [hu, Pi.smul_apply, smul_eq_mul]; ring⟩
    1 fun f ↦ by
      rw [one_mul, L1.norm_eq_integral_norm]
      exact norm_integral_le_of_norm_le (L1.integrable_coeFn f).norm
        (ae_of_all _ fun _ ↦ by rw [norm_mul, norm_exp_I_mul_mul, one_mul])

private theorem fourierLpCLM_convL1 (t : ℝ) (f g : L1C) :
    fourierLpCLM t (convL1 f g) = fourierLpCLM t f * fourierLpCLM t g := by
  have htr (y : ℝ) : fourierLpCLM t (μ₀.translateLp 1 (-y) g) =
      Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) * fourierLpCLM t g := by
    dsimp only [fourierLpCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
    have hae : (fun u : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) *
          (μ₀.translateLp 1 (-y) g) u) =ᵐ[μ₀]
        fun u : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) * g (u + -y) := by
      filter_upwards [Measure.coeFn_translateLp (mu := μ₀) (-y) g] with u hu; rw [hu]; rfl
    rw [integral_congr_ae hae, ← integral_add_right_eq_self (μ := μ₀)
      (fun u : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) * g (u + -y)) y]
    simp only [add_neg_cancel_right, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_); dsimp only
    rw [show Complex.I * (t : ℂ) * ((u + y : ℝ) : ℂ) =
      Complex.I * (t : ℂ) * (y : ℂ) + Complex.I * (t : ℂ) * (u : ℂ) by push_cast; ring,
      Complex.exp_add, mul_assoc]
  rw [convL1_apply, ← (fourierLpCLM t).integral_comp_comm (integrable_smul_translateLp_complex f g)]
  simp only [map_smul, htr, smul_eq_mul]
  rw [show (fun y : ℝ ↦ f y * (Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) * fourierLpCLM t g)) =
    fun y : ℝ ↦ (Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) * f y) * fourierLpCLM t g by
    ext y; ring, integral_mul_const]; rfl

/-- Fourier evaluation algebra homomorphism `x ↦ x.scalar + ∫ u, exp(i t u) x.func(u)` on
`UnitalL1` at frequency `t : ℝ`. -/
def fourierHom (t : ℝ) : UnitalL1 →ₐ[ℂ] ℂ where
  toFun x := x.scalar + fourierLpCLM t x.func
  map_one' := by simp
  map_mul' _ _ := by
    simp only [mul_scalar, mul_func, map_add, map_smul, smul_eq_mul, fourierLpCLM_convL1]; ring
  map_zero' := by simp
  map_add' _ _ := by simp only [add_scalar, add_func, map_add]; ring
  commutes' _ := by simp

/-- Pointwise integral formula for `UnitalL1.fourierHom`. -/
@[grind =] theorem fourierHom_apply (t : ℝ) (x : UnitalL1) :
    fourierHom t x =
      x.scalar + ∫ u : ℝ, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) * x.func u := by rfl

/-- The augmentation character viewed in `WeakDual.characterSpace ℂ UnitalL1`. -/
def augChar : WeakDual.characterSpace ℂ UnitalL1 :=
  ⟨LinearMap.mkContinuous augHom.toLinearMap 1 fun x ↦ by
      simp only [AlgHom.toLinearMap_apply, augHom_apply, one_mul, norm_def]
      linarith [norm_nonneg x.func],
    by rw [WeakDual.CharacterSpace.eq_set_map_one_map_mul]; exact ⟨augHom.map_one, augHom.map_mul⟩⟩

/-- Coercion of `augChar` agrees with `augHom`. -/
@[simp] theorem augChar_apply (x : UnitalL1) : augChar x = augHom x := by rfl

/-- The Fourier character at `t : ℝ` viewed in `WeakDual.characterSpace ℂ UnitalL1`. -/
def fourierChar (t : ℝ) : WeakDual.characterSpace ℂ UnitalL1 :=
  ⟨LinearMap.mkContinuous (fourierHom t).toLinearMap 1 fun x ↦ by
      simp only [AlgHom.toLinearMap_apply, fourierHom_apply, one_mul, norm_def]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_); rw [L1.norm_eq_integral_norm]
      exact norm_integral_le_of_norm_le (L1.integrable_coeFn x.func).norm
        (ae_of_all _ fun _ ↦ by rw [norm_mul, norm_exp_I_mul_mul, one_mul]),
    by
      rw [WeakDual.CharacterSpace.eq_set_map_one_map_mul]
      exact ⟨(fourierHom t).map_one, (fourierHom t).map_mul⟩⟩

/-- Coercion of `fourierChar t` agrees with `fourierHom t`. -/
@[simp] theorem fourierChar_apply (t : ℝ) (x : UnitalL1) : fourierChar t x = fourierHom t x := by
  rfl

private theorem exists_real_freq_of_addChar {η : ℝ → ℂ} (hcont : Continuous η) (h0 : η 0 = 1)
    (hmul : ∀ x y : ℝ, η (x + y) = η x * η y) (hbdd : ∀ x : ℝ, ‖η x‖ ≤ 1) :
    ∃ t : ℝ, ∀ x : ℝ, η x = Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) := by
  have hre_cont : Continuous (fun u : ℝ ↦ (η u).re) := Complex.continuous_re.comp hcont
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_lt continuous_const hre_cont).mem_nhds (by rw [h0]; norm_num : (1 / 2 : ℝ) < (η 0).re))
  have hr_pos : 0 < δ / 2 := half_pos hδ_pos
  let A : ℂ := ∫ u in (0 : ℝ)..(δ / 2), η u
  have hA_ne : A ≠ 0 := fun hA0 ↦ by
    have hre0 : A.re = 0 := by simp [hA0]
    have hre_int : A.re = ∫ u in (0 : ℝ)..(δ / 2), (η u).re :=
      (Complex.reCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable 0 (δ / 2))).symm
    have hle := intervalIntegral.integral_mono_on (μ := volume) hr_pos.le
      (f := fun _ ↦ (1 / 2 : ℝ)) intervalIntegrable_const
      (hre_cont.intervalIntegrable 0 (δ / 2)) fun u hu ↦ (hδ_ball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hu.1]; linarith [hu.2])).le
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle; linarith
  let c : ℂ := A⁻¹ * (η (δ / 2) - 1)
  have hshift (x : ℝ) :
      η x = A⁻¹ * ((∫ v in (0 : ℝ)..(x + δ / 2), η v) - ∫ v in (0 : ℝ)..x, η v) := by
    have h1 : A * η x = ∫ v in x..(x + δ / 2), η v := by
      dsimp only [A]; rw [← intervalIntegral.integral_mul_const]; simp_rw [← hmul]
      simp [zero_add, add_comm (δ / 2) x, intervalIntegral.integral_comp_add_right]
    have h2 : ∫ v in x..(x + δ / 2), η v =
        (∫ v in (0 : ℝ)..(x + δ / 2), η v) - ∫ v in (0 : ℝ)..x, η v := by
      rw [eq_sub_iff_add_eq', intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 x) (hcont.intervalIntegrable x (x + δ / 2))]
    rw [← h1.trans h2, inv_mul_cancel_left₀ hA_ne]
  have hderiv (x : ℝ) : HasDerivAt η (c * η x) x := by
    let g : ℝ → ℝ := fun z ↦ z + δ / 2
    have hftc : HasDerivAt (fun u : ℝ ↦ ∫ v in (0 : ℝ)..u, η v) (η (g x)) (g x) :=
      intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 (g x))
        (hcont.stronglyMeasurableAtFilter μ₀ (𝓝 (g x))) hcont.continuousAt
    have hd₁ : HasDerivAt (fun z : ℝ ↦ ∫ v in (0 : ℝ)..(z + δ / 2), η v) (η (x + δ / 2)) x := by
      simpa [Function.comp_def, g] using HasDerivAt.scomp x hftc ((hasDerivAt_id x).add_const _)
    have hd₂ := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 x)
      (hcont.stronglyMeasurableAtFilter μ₀ (𝓝 x)) hcont.continuousAt
    have hd := ((hd₁.sub hd₂).const_mul A⁻¹).congr_of_eventuallyEq (Eventually.of_forall hshift)
    rwa [show A⁻¹ * (η (x + δ / 2) - η x) = c * η x by rw [hmul]; dsimp only [c]; ring] at hd
  let F : ℝ → ℂ := fun x ↦ η x * Complex.exp (-c * (x : ℂ))
  have hF_deriv (x : ℝ) : HasDerivAt F 0 x := by
    have hlin : HasDerivAt (fun y : ℝ ↦ -c * (y : ℂ)) (-c * 1) x :=
      (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-c)
    convert (hderiv x).mul hlin.cexp using 1; ring
  have hη_exp (x : ℝ) : η x = Complex.exp (c * (x : ℂ)) := by
    have hx := is_const_of_deriv_eq_zero (fun y ↦ (hF_deriv y).differentiableAt)
      (fun y ↦ (hF_deriv y).deriv) x 0
    simp only [F, h0, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hx
    calc η x = (η x * Complex.exp (-c * (x : ℂ))) * Complex.exp (c * (x : ℂ)) := by
          rw [mul_assoc, ← Complex.exp_add]; simp
      _ = Complex.exp (c * (x : ℂ)) := by rw [hx, one_mul]
  have hre0 : c.re = 0 := by
    have h1 := hbdd 1; rw [hη_exp 1, Complex.ofReal_one, mul_one, Complex.norm_exp] at h1
    have h2 := hbdd (-1); rw [hη_exp (-1), Complex.ofReal_neg, Complex.ofReal_one, mul_neg,
      mul_one, Complex.norm_exp, Complex.neg_re] at h2
    linarith [Real.exp_le_one_iff.mp h1, Real.exp_le_one_iff.mp h2]
  let t₀ : ℝ := c.im
  have hc_eq : c = Complex.I * (t₀ : ℂ) := by apply Complex.ext <;> simp [hre0, t₀]
  exact ⟨t₀, fun x ↦ by rw [hη_exp x, hc_eq]⟩

/-- Every Gelfand character of `UnitalL1` is either the augmentation character `augChar` or a
Fourier evaluation character `fourierChar t` for some `t : ℝ`. -/
theorem eq_augChar_or_exists_fourierChar (φ : WeakDual.characterSpace ℂ UnitalL1) :
    φ = augChar ∨ ∃ t : ℝ, φ = fourierChar t := by
  have hnorm_le (x : UnitalL1) : ‖φ x‖ ≤ ‖x‖ :=
    spectrum.norm_le_norm_of_mem (WeakDual.CharacterSpace.apply_mem_spectrum φ x)
  have hdecomp (x : UnitalL1) : φ x = x.scalar + φ ⟨0, x.func⟩ := by
    have hx : x = algebraMap ℂ UnitalL1 x.scalar + ⟨0, x.func⟩ := by apply UnitalL1.ext <;> simp
    conv_lhs => rw [hx]
    rw [map_add, AlgHomClass.commutes φ x.scalar]; rfl
  by_cases hzero : ∀ f : L1C, φ ⟨0, f⟩ = 0
  · left; ext x; rw [hdecomp x, hzero x.func, add_zero, augChar_apply, augHom_apply]
  · right; push Not at hzero; obtain ⟨f₀, hf₀⟩ := hzero
    let emb : L1C →L[ℂ] UnitalL1 := LinearMap.mkContinuous
      ⟨⟨fun f ↦ ⟨0, f⟩, fun _ _ ↦ by apply UnitalL1.ext <;> simp⟩,
        fun _ _ ↦ by apply UnitalL1.ext <;> simp⟩ 1 fun f ↦ by simp [norm_def]
    let L : L1C →L[ℂ] ℂ := (WeakDual.CharacterSpace.toCLM φ).comp emb
    have hL_mul (f g : L1C) : L (convL1 f g) = L f * L g := by
      change φ ⟨0, convL1 f g⟩ = φ ⟨0, f⟩ * φ ⟨0, g⟩
      rw [show (⟨0, convL1 f g⟩ : UnitalL1) = ⟨0, f⟩ * ⟨0, g⟩ by apply UnitalL1.ext <;> simp]
      exact map_mul φ _ _
    let η : ℝ → ℂ := fun y ↦ L (μ₀.translateLp 1 (-y) f₀) / L f₀
    have hLf₀ : L f₀ ≠ 0 := hf₀
    have hη_cont : Continuous η := (L.continuous.comp
      ((Measure.continuous_translateLp ENNReal.one_ne_top f₀).comp continuous_neg)).div_const _
    have hη0 : η 0 = 1 := by simp [η, div_self hLf₀]
    have hL_trans (y : ℝ) (g : L1C) : L (μ₀.translateLp 1 (-y) g) = η y * L g := by
      have h1 := congrArg L (show convL1 (μ₀.translateLp 1 (-y) g) f₀ =
          convL1 (μ₀.translateLp 1 (-y) f₀) g by
        rw [← translateLp_convL1_left, convL1_comm g f₀, translateLp_convL1_left])
      rw [hL_mul, hL_mul] at h1; dsimp only [η]; field_simp [hLf₀]; linear_combination h1
    have hη_mul (x y : ℝ) : η (x + y) = η x * η y := by
      dsimp only [η]; rw [show μ₀.translateLp 1 (-(x + y)) f₀ =
          μ₀.translateLp 1 (-x) (μ₀.translateLp 1 (-y) f₀) by
        rw [neg_add_rev, add_comm (-y) (-x), Measure.translateLp_add,
          LinearIsometryEquiv.trans_apply], hL_trans x, mul_div_assoc]
    have hη_bdd (y : ℝ) : ‖η y‖ ≤ 1 := by
      by_contra! hgt
      have hpow (n : ℕ) : ‖η y‖ ^ n * ‖L f₀‖ ≤ ‖f₀‖ := by
        have hind : ∀ k : ℕ, η (k • y) = η y ^ k := fun k ↦ by
          induction k with | zero => simp [hη0] | succ k ih => rw [succ_nsmul, hη_mul, ih, pow_succ]
        calc ‖η y‖ ^ n * ‖L f₀‖ = ‖η (n • y) * L f₀‖ := by rw [← norm_pow, ← hind, norm_mul]
          _ = ‖φ ⟨0, μ₀.translateLp 1 (-(n • y)) f₀⟩‖ := by
            rw [show η (n • y) * L f₀ = L (μ₀.translateLp 1 (-(n • y)) f₀) from
              div_mul_cancel₀ _ hLf₀]; rfl
          _ ≤ ‖(⟨0, μ₀.translateLp 1 (-(n • y)) f₀⟩ : UnitalL1)‖ := hnorm_le _
          _ = ‖f₀‖ := by
            rw [norm_def]; simp only [norm_zero, zero_add]; exact LinearIsometryEquiv.norm_map _ f₀
      obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hgt).eventually
        (eventually_gt_atTop (‖f₀‖ / ‖L f₀‖))).exists
      linarith [hpow n, (div_lt_iff₀ (norm_pos_iff.mpr hLf₀)).mp hn]
    obtain ⟨t, ht⟩ := exists_real_freq_of_addChar hη_cont hη0 hη_mul hη_bdd
    refine ⟨t, ?_⟩; ext x; rw [hdecomp x, fourierChar_apply, fourierHom_apply]; congr 1
    have hint_f : L (convL1 x.func f₀) = ∫ y : ℝ, x.func y * L (μ₀.translateLp 1 (-y) f₀) := by
      rw [convL1_apply, ← L.integral_comp_comm (integrable_smul_translateLp_complex x.func f₀)]
      simp only [map_smul, smul_eq_mul]
    refine mul_right_cancel₀ hLf₀ ?_; change L x.func * L f₀ = _
    rw [← hL_mul, hint_f, ← integral_mul_const]; refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [show L (μ₀.translateLp 1 (-y) f₀) = η y * L f₀ from
      (div_mul_cancel₀ _ hLf₀).symm, ht y]; ring

/-! ### Half-line exponential kernel, character homeomorphism, and spectrum -/

private def posExpFun (x : ℝ) : ℂ := if 0 < x then (Real.exp (-x) : ℂ) else 0

private theorem integrable_posExpFun : Integrable posExpFun μ₀ := by
  have hr : IntegrableOn (fun x : ℝ ↦ Real.exp (-x)) (Ioi (0 : ℝ)) μ₀ := by
    simpa [neg_mul] using integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) 0
  exact ((integrable_indicator_iff measurableSet_Ioi).mpr
    (Complex.ofRealCLM.integrable_comp hr)).congr
    (ae_of_all _ fun x ↦ by simp [posExpFun, indicator])

private theorem integral_exp_mul_posExpFun (t : ℝ) :
    ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * posExpFun x =
      (1 - Complex.I * (t : ℂ))⁻¹ := by
  let a : ℂ := -1 + Complex.I * (t : ℂ)
  have heq : (fun x : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * posExpFun x) =
      (Ioi (0 : ℝ)).indicator (fun x : ℝ ↦ Complex.exp (a * (x : ℂ))) := by
    ext x; by_cases hx : 0 < x
    · simp only [posExpFun, hx, ↓reduceIte, mem_Ioi, indicator_of_mem, Complex.ofReal_exp,
        Complex.ofReal_neg, ← Complex.exp_add]; congr 1; dsimp only [a]; ring
    · simp [posExpFun, hx, indicator_of_notMem]
  rw [heq, integral_indicator measurableSet_Ioi,
    integral_exp_mul_complex_Ioi (by simp [a] : a.re < 0) 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, a]
  have h1 : -1 + Complex.I * (t : ℂ) ≠ 0 := fun h0 ↦ by have := congrArg Complex.re h0; simp at this
  have h2 : 1 - Complex.I * (t : ℂ) ≠ 0 := fun h0 ↦ by have := congrArg Complex.re h0; simp at this
  field_simp [h1, h2]; ring

private theorem fourierChar_ePos (t : ℝ) :
    fourierChar t ⟨0, integrable_posExpFun.toL1 posExpFun⟩ = (1 - Complex.I * (t : ℂ))⁻¹ := by
  rw [fourierChar_apply, fourierHom_apply, zero_add, ← integral_exp_mul_posExpFun t]
  refine integral_congr_ae ?_; filter_upwards [integrable_posExpFun.coeFn_toL1] with u hu; rw [hu]

private theorem fourierChar_ne_augChar (t : ℝ) : fourierChar t ≠ augChar := fun h ↦ by
  have heval := congrArg (fun φ : CharSp ↦ φ ⟨0, integrable_posExpFun.toL1 posExpFun⟩) h
  rw [fourierChar_ePos, augChar_apply, augHom_apply, inv_eq_zero] at heval
  have := congrArg Complex.re heval; simp at this

private theorem fourierChar_injective : Function.Injective fourierChar := fun t₁ t₂ h ↦ by
  have heval := congrArg (fun φ : CharSp ↦ φ ⟨0, integrable_posExpFun.toL1 posExpFun⟩) h
  rwa [fourierChar_ePos, fourierChar_ePos, inv_inj, sub_right_inj,
    mul_right_inj' Complex.I_ne_zero, Complex.ofReal_inj] at heval

private theorem continuous_fourierHom_eval (x : UnitalL1) :
    Continuous (fun t : ℝ ↦ fourierHom t x) :=
  continuous_const.add <| continuous_of_dominated
    (fun t ↦ (integrable_exp_I_mul_lp t x.func).aestronglyMeasurable)
    (fun _ ↦ ae_of_all _ fun _ ↦ by rw [norm_mul, norm_exp_I_mul_mul, one_mul])
    (L1.integrable_coeFn x.func).norm (ae_of_all _ fun _ ↦ by fun_prop)

private theorem tendsto_fourierHom_cocompact (x : UnitalL1) :
    Tendsto (fun t : ℝ ↦ fourierHom t x) (cocompact ℝ) (𝓝 (augHom x)) := by
  let κ : ℝ ≃ₜ ℝ := Homeomorph.mulLeft₀ (-(1 / (2 * Real.pi)))
    (neg_ne_zero.mpr (one_div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)))
  have hcomp := (Real.tendsto_integral_exp_smul_cocompact (x.func : ℝ → ℂ)).comp κ.map_cocompact.le
  dsimp only [Function.comp_def] at hcomp
  have heq : (fun t : ℝ ↦ ∫ v : ℝ, Real.fourierChar (-(v * κ t)) • (x.func : ℝ → ℂ) v) =
      fun t : ℝ ↦ ∫ u : ℝ, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) * x.func u := by
    ext t; refine integral_congr_ae (ae_of_all _ fun u ↦ ?_); dsimp only
    rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]; congr 2
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have hreal : 2 * Real.pi * -(u * (-(1 / (2 * Real.pi)) * t)) = t * u := by field_simp [hpi]
    simp only [κ, Homeomorph.coe_mulLeft₀]; rw [hreal]; push_cast; ring
  rw [heq] at hcomp; simpa [fourierHom_apply, augHom_apply] using tendsto_const_nhds.add hcomp

private def charEquiv : OnePoint ℝ ≃ CharSp :=
  Equiv.ofBijective (fun z : OnePoint ℝ ↦ OnePoint.elim z augChar fourierChar)
    ⟨fun z₁ z₂ h ↦ by
        induction z₁ using OnePoint.rec <;> induction z₂ using OnePoint.rec
        · rfl
        · exact absurd h.symm (fourierChar_ne_augChar _)
        · exact absurd h (fourierChar_ne_augChar _)
        · exact congrArg OnePoint.some (fourierChar_injective h),
      fun φ ↦ by
        rcases eq_augChar_or_exists_fourierChar φ with rfl | ⟨t, rfl⟩
        exacts [⟨∞, rfl⟩, ⟨(t : OnePoint ℝ), rfl⟩]⟩

private theorem charEquiv_continuous : Continuous charEquiv := by
  refine Continuous.subtype_mk (WeakDual.continuous_of_continuous_eval fun x ↦ ?_) _
  let Fx : C(OnePoint ℝ, ℂ) := OnePoint.continuousMapMk
    ⟨fun t : ℝ ↦ fourierHom t x, continuous_fourierHom_eval x⟩ (augHom x)
    (by rw [Filter.coclosedCompact_eq_cocompact]; exact tendsto_fourierHom_cocompact x)
  exact Fx.continuous.congr fun z ↦ by induction z using OnePoint.rec <;> rfl

/-- Homeomorphism identifying the one-point compactification `OnePoint ℝ` with the Gelfand
character space `WeakDual.characterSpace ℂ UnitalL1` (`∞ ↦ augChar`, `(t : ℝ) ↦ fourierChar t`). -/
def charHomeo : OnePoint ℝ ≃ₜ WeakDual.characterSpace ℂ UnitalL1 :=
  charEquiv_continuous.homeoOfEquivCompactToT2

/-- `charHomeo` sends `∞` to the augmentation character `augChar`. -/
@[simp] theorem charHomeo_infty : charHomeo ∞ = augChar := OnePoint.elim_infty augChar fourierChar

/-- `charHomeo` sends each finite frequency `t : ℝ` to `fourierChar t`. -/
@[simp] theorem charHomeo_coe (t : ℝ) : charHomeo (t : OnePoint ℝ) = fourierChar t :=
  OnePoint.elim_some augChar fourierChar t

/-- The complex spectrum of `x : UnitalL1` consists of `augHom x` together with the range of its
Fourier transform `t ↦ fourierHom t x`. -/
theorem spectrum_eq (x : UnitalL1) :
    spectrum ℂ x = insert (augHom x) (range fun t : ℝ ↦ fourierHom t x) := by
  ext z; rw [WeakDual.CharacterSpace.mem_spectrum_iff_exists, mem_insert_iff, mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨φ, rfl⟩; rcases eq_augChar_or_exists_fourierChar φ with rfl | ⟨t, rfl⟩
    exacts [Or.inl rfl, Or.inr ⟨t, rfl⟩]
  · rintro (rfl | ⟨t, rfl⟩); exacts [⟨augChar, rfl⟩, ⟨fourierChar t, rfl⟩]

/-! ### Conjugate reflection, Stone--Weierstrass density, and Banach-algebra logarithms -/

private def negLpEquiv : L1C ≃ₗᵢ[ℝ] L1C :=
  Lp.compMeasurePreservingₗᵢEquiv ℝ (Measure.measurePreserving_neg μ₀)
    (Measure.measurePreserving_neg μ₀) (EventuallyEq.of_eq (funext neg_neg))

/-- Conjugate-reflection involution on `UnitalL1`, conjugating `scalar` and sending `func` to
`u ↦ star (func (-u))`. -/
def conjReflect (x : UnitalL1) : UnitalL1 :=
  ⟨star x.scalar, Complex.conjCLE.toContinuousLinearMap.compLpL 1 μ₀ (negLpEquiv x.func)⟩

/-- Conjugate reflection conjugates the augmentation character. -/
@[simp] theorem augHom_conjReflect (x : UnitalL1) : augHom (conjReflect x) = star (augHom x) := by
  rfl

/-- Conjugate reflection conjugates every Fourier character evaluation. -/
@[simp] theorem fourierHom_conjReflect (t : ℝ) (x : UnitalL1) :
    fourierHom t (conjReflect x) = star (fourierHom t x) := by
  simp only [fourierHom_apply, conjReflect, star_add]; congr 1
  have hae : (fun u : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) *
        (Complex.conjCLE.toContinuousLinearMap.compLpL 1 μ₀ (negLpEquiv x.func)) u) =ᵐ[μ₀]
      fun u : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) * star (x.func (-u)) := by
    filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL (negLpEquiv x.func),
      Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ (Measure.measurePreserving_neg μ₀)
        (Measure.measurePreserving_neg μ₀) (EventuallyEq.of_eq (funext neg_neg)) x.func]
      with u h₁ h₂
    rw [h₁]; dsimp only [negLpEquiv]; rw [h₂]; rfl
  rw [integral_congr_ae hae, ← integral_neg_eq_self
    (fun u : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) * star (x.func (-u))) μ₀]
  simp only [neg_neg, Complex.star_def]; rw [← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only; rw [map_mul, ← Complex.exp_conj]; congr 2; simp [mul_assoc]

/-- The range of `WeakDual.gelfandTransform ℂ UnitalL1` as a `StarSubalgebra` of
`C(characterSpace ℂ UnitalL1, ℂ)`. -/
def gelfandStarSubalgebra : StarSubalgebra ℂ C(WeakDual.characterSpace ℂ UnitalL1, ℂ) where
  toSubalgebra := (WeakDual.gelfandTransform ℂ UnitalL1).range
  star_mem' := by
    rintro _ ⟨x, rfl⟩; refine ⟨conjReflect x, ?_⟩; ext φ
    rcases eq_augChar_or_exists_fourierChar φ with rfl | ⟨t, rfl⟩
    exacts [augHom_conjReflect x, fourierHom_conjReflect t x]

/-- Gelfand transforms of `UnitalL1` are uniformly dense in `C(characterSpace ℂ UnitalL1, ℂ)`. -/
theorem topologicalClosure_gelfandStarSubalgebra :
    gelfandStarSubalgebra.topologicalClosure = ⊤ := by
  apply ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints; intro φ₁ φ₂ hne
  obtain ⟨x, hx⟩ : ∃ x : UnitalL1, φ₁ x ≠ φ₂ x := by
    by_contra! hall; exact hne (WeakDual.CharacterSpace.ext hall)
  exact ⟨_, ⟨WeakDual.gelfandTransform ℂ UnitalL1 x, ⟨x, rfl⟩, rfl⟩, hx⟩

private theorem char_exp (φ : CharSp) (w : UnitalL1) : φ (NormedSpace.exp w) = Complex.exp (φ w) :=
  by rw [NormedSpace.map_exp φ (map_continuous φ) w, Complex.exp_eq_exp_ℂ]

/-- Any element `u : UnitalL1` whose Gelfand transform admits a continuous logarithm on
`OnePoint ℝ` (`H` continuous on `ℝ` with cocompact limit `z_inf`, `augHom u = exp z_inf`, and
`fourierHom t u = exp (H t)`) is a Banach-algebra exponential `NormedSpace.exp w`. -/
theorem exists_exp_eq_of_continuous_log {u : UnitalL1} {H : ℝ → ℂ} (hH : Continuous H)
    {z_inf : ℂ} (hlim : Tendsto H (cocompact ℝ) (𝓝 z_inf)) (haug : augHom u = Complex.exp z_inf)
    (hfourier : ∀ t : ℝ, fourierHom t u = Complex.exp (H t)) :
    ∃ w : UnitalL1, NormedSpace.exp w = u := by
  let H_op : C(OnePoint ℝ, ℂ) := OnePoint.continuousMapMk ⟨H, hH⟩ z_inf
    (by rwa [Filter.coclosedCompact_eq_cocompact])
  let H_char : C(CharSp, ℂ) := H_op.comp ⟨charHomeo.symm, charHomeo.symm.continuous⟩
  have hH_char (φ : CharSp) : φ u = Complex.exp (H_char φ) := by
    obtain ⟨z, rfl⟩ := charHomeo.surjective φ
    have hz : H_char (charHomeo z) = H_op z := by simp [H_char]
    rw [hz]; induction z using OnePoint.rec with
    | infty => simpa [H_op, OnePoint.continuousMapMk] using haug
    | coe t => simpa [H_op, OnePoint.continuousMapMk] using hfourier t
  have hmem : H_char ∈ gelfandStarSubalgebra.topologicalClosure := by
    rw [topologicalClosure_gelfandStarSubalgebra]; trivial
  obtain ⟨_, ⟨p, rfl⟩, hp_norm⟩ := Metric.mem_closure_iff.mp hmem 1 one_pos
  rw [dist_eq_norm] at hp_norm
  let v : UnitalL1 := u * NormedSpace.exp (-p)
  have hv_re (φ : CharSp) : 0 < (φ v).re := by
    have hdiff : ‖H_char φ - φ p‖ < 1 := (ContinuousMap.norm_coe_le_norm
      (H_char - WeakDual.gelfandTransform ℂ UnitalL1 p) φ).trans_lt hp_norm
    rw [show φ v = Complex.exp (H_char φ - φ p) by
      simp only [v, map_mul, char_exp, map_neg, hH_char, ← Complex.exp_add, sub_eq_add_neg],
      Complex.exp_re]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp
      (by linarith [Complex.abs_im_le_norm (H_char φ - φ p), Real.pi_gt_three])))
  have hcont_alg : Continuous (algebraMap ℂ UnitalL1) :=
    (continuous_id.smul continuous_const).congr fun c ↦ (Algebra.algebraMap_eq_smul_one c).symm
  let γ : Icc (0 : ℝ) 1 → UnitalL1 := fun s ↦
    algebraMap ℂ UnitalL1 (((1 - (s : ℝ)) : ℝ) : ℂ) + algebraMap ℂ UnitalL1 ((s : ℝ) : ℂ) * v
  have hγ_unit (s : Icc (0 : ℝ) 1) : IsUnit (γ s) := by
    by_contra hnu; obtain ⟨φ, hφ0⟩ := WeakDual.CharacterSpace.exists_apply_eq_zero hnu
    have hre_pos : 0 < (φ (γ s)).re := by
      rw [show φ (γ s) = (((1 - (s : ℝ)) : ℝ) : ℂ) + ((s : ℝ) : ℂ) * φ v by
        simp [γ, AlgHomClass.commutes φ]]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      rcases eq_or_lt_of_le s.property.1 with hs0 | hs_pos
      · rw [← hs0]; norm_num
      · nlinarith [s.property.2, hv_re φ]
    rw [hφ0, Complex.zero_re] at hre_pos; exact lt_irrefl 0 hre_pos
  let γu : Icc (0 : ℝ) 1 → UnitalL1ˣ := fun s ↦ (hγ_unit s).unit
  have hγu_cont : Continuous γu := Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr <|
    (hcont_alg.comp (Complex.continuous_ofReal.comp
      (continuous_const.sub continuous_subtypeVal))).add
      ((hcont_alg.comp (Complex.continuous_ofReal.comp continuous_subtypeVal)).mul
        continuous_const)
  have hγu0 : γu ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 1 := Units.ext (by simp [γu, γ])
  have hpre : IsPreconnected (univ : Set (Icc (0 : ℝ) 1)) :=
    @isPreconnected_univ _ _ (Subtype.preconnectedSpace (convex_Icc (0 : ℝ) 1).isPreconnected)
  have hcomp_mem : γu ⟨1, right_mem_Icc.mpr zero_le_one⟩ ∈ connectedComponent (1 : UnitalL1ˣ) := by
    rw [← hγu0]; exact (hpre.image γu hγu_cont.continuousOn).subset_connectedComponent
      ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, mem_univ _, rfl⟩
      ⟨⟨1, right_mem_Icc.mpr zero_le_one⟩, mem_univ _, rfl⟩
  rw [NormedSpace.connectedComponent_one_eq_preimage_range_exp] at hcomp_mem
  obtain ⟨q, hq⟩ := hcomp_mem; refine ⟨q + p, ?_⟩
  rw [NormedSpace.exp_add_of_commute (Commute.all q p), show NormedSpace.exp q = v by
    simpa [γu, γ] using hq]
  simp only [v, mul_assoc, ← NormedSpace.exp_add_of_commute (Commute.all (-p) p),
    neg_add_cancel, NormedSpace.exp_zero, mul_one]

/-! ### Cayley element and inverse in `UnitalL1` -/

/-- The Cayley element in `UnitalL1` with scalar `-1` and kernel `x ↦ 2 e^{-x} 1_{(0, ∞)}(x)`,
whose Fourier transform is `(1 + i t) / (1 - i t)`. -/
def cayleyElem : UnitalL1 := ⟨-1, (2 : ℂ) • integrable_posExpFun.toL1 posExpFun⟩

/-- Inverse Cayley element `conjReflect cayleyElem` with scalar `-1` and reflected half-line kernel
`x ↦ 2 e^{x} 1_{(-∞, 0)}(x)`, whose Fourier transform is `(1 - i t) / (1 + i t)`. -/
def cayleyInv : UnitalL1 := conjReflect cayleyElem

/-- Augmentation value of `cayleyElem`. -/
@[simp] theorem augHom_cayleyElem : augHom cayleyElem = -1 := by rfl

/-- Augmentation value of `cayleyInv`. -/
@[simp] theorem augHom_cayleyInv : augHom cayleyInv = -1 := by simp [cayleyInv]

/-- Fourier evaluation of `cayleyElem` equals the Cayley rational phase `(1 + i t) / (1 - i t)`. -/
@[simp] theorem fourierHom_cayleyElem (t : ℝ) :
    fourierHom t cayleyElem = (1 + Complex.I * (t : ℂ)) / (1 - Complex.I * (t : ℂ)) := by
  have hden : 1 - Complex.I * (t : ℂ) ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0; simp at this
  have hint : (∫ u : ℝ, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) * cayleyElem.func u) =
      (2 : ℂ) * (1 - Complex.I * (t : ℂ))⁻¹ := by
    rw [← integral_exp_mul_posExpFun t, ← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul (2 : ℂ) (integrable_posExpFun.toL1 posExpFun),
      integrable_posExpFun.coeFn_toL1] with u hu₁ hu₂
    change Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) *
      (((2 : ℂ) • integrable_posExpFun.toL1 posExpFun) u) = _
    rw [hu₁, Pi.smul_apply, hu₂, smul_eq_mul]; ring
  rw [fourierHom_apply, hint]
  change (-1 : ℂ) + (2 : ℂ) * (1 - Complex.I * (t : ℂ))⁻¹ = _; field_simp [hden]; ring

/-- Fourier evaluation of `cayleyInv` equals `(1 - i t) / (1 + i t)`. -/
@[simp] theorem fourierHom_cayleyInv (t : ℝ) :
    fourierHom t cayleyInv = (1 - Complex.I * (t : ℂ)) / (1 + Complex.I * (t : ℂ)) := by
  simp [cayleyInv, sub_eq_add_neg]

/-- `cayleyElem` is invertible in `UnitalL1`. -/
theorem isUnit_cayleyElem : IsUnit cayleyElem := by
  by_contra hnu; obtain ⟨φ, hφ⟩ := WeakDual.CharacterSpace.exists_apply_eq_zero hnu
  rcases eq_augChar_or_exists_fourierChar φ with rfl | ⟨t, rfl⟩
  · simp at hφ
  · rw [fourierChar_apply, fourierHom_cayleyElem, div_eq_zero_iff] at hφ
    rcases hφ with h1 | h2 <;> (have := congrArg Complex.re ‹_›; simp at this)

/-- `cayleyElem` packaged as a unit in `UnitalL1ˣ`. -/
def cayleyUnit : UnitalL1ˣ := isUnit_cayleyElem.unit

/-- Underlying algebra element of `cayleyUnit`. -/
@[simp] theorem val_cayleyUnit : (cayleyUnit : UnitalL1) = cayleyElem := by rfl

private theorem map_cayleyUnit_zpow (φ : UnitalL1 →ₐ[ℂ] ℂ) (m : ℤ) :
    φ (↑(cayleyUnit ^ m) : UnitalL1) = (φ cayleyElem) ^ m := by
  let ψ : UnitalL1ˣ →* ℂˣ := Units.map φ.toMonoidHom
  have h1 : (ψ (cayleyUnit ^ m) : ℂ) = (ψ cayleyUnit : ℂ) ^ m := by
    rw [map_zpow, Units.val_zpow_eq_zpow_val]
  exact h1

/-! ### Main factorization: even Cayley winding plus real $L^1$ logarithm -/

private theorem eq_zero_of_continuous_exp_eq_one {f : ℝ → ℂ} (hf : Continuous f) (hf0 : f 0 = 0)
    (hexp : ∀ t : ℝ, Complex.exp (f t) = 1) (t : ℝ) : f t = 0 := by
  have hint (u : ℝ) : (f u).re = 0 ∧ ∃ n : ℤ, (f u).im / (2 * Real.pi) = n := by
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (hexp u)
    exact ⟨by rw [hn]; simp, n, by
      rw [show (f u).im = n * (2 * Real.pi) by rw [hn]; simp [mul_assoc],
        mul_div_cancel_right₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero)]⟩
  by_contra hne; obtain ⟨n, hn⟩ := (hint t).2
  have hn0 : n ≠ 0 := fun h0 ↦ hne (Complex.ext (hint t).1
    ((div_eq_zero_iff.mp (by simpa [h0] using hn)).resolve_right
      (mul_ne_zero two_ne_zero Real.pi_ne_zero)))
  let q : ℝ → ℝ := fun s ↦ ((f (s * t)).im / (2 * Real.pi)) ^ 2
  have hq : Continuous q := ((Complex.continuous_im.comp
    (hf.comp (continuous_id.mul continuous_const))).div_const _).pow 2
  have hmem : (1 / 4 : ℝ) ∈ Icc (q 0) (q 1) := ⟨by simp [q, hf0], by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
      exact_mod_cast (by
        rcases lt_or_gt_of_ne hn0 with h | h
        · have := Int.le_sub_one_of_lt h; nlinarith
        · nlinarith : (1 : ℤ) ≤ n ^ 2)
    simpa [q, hn] using (by norm_num : (1 / 4 : ℝ) ≤ 1).trans h1⟩
  obtain ⟨s, _, hs⟩ := intermediate_value_Icc zero_le_one hq.continuousOn hmem
  obtain ⟨m, hm⟩ := (hint (s * t)).2
  have hm4 : (4 : ℤ) * m ^ 2 = 1 := by
    exact_mod_cast (by dsimp only [q] at hs; rw [hm] at hs; linarith : (4 : ℝ) * (m : ℝ) ^ 2 = 1)
  rcases lt_trichotomy m 0 with h | rfl | h
  · have := Int.le_sub_one_of_lt h; nlinarith
  · norm_num at hm4
  · nlinarith

private theorem exp_two_I_mul_arctan (t : ℝ) :
    Complex.exp (2 * Complex.I * (Real.arctan t : ℂ)) =
      (1 + Complex.I * (t : ℂ)) / (1 - Complex.I * (t : ℂ)) := by
  let θ : ℝ := Real.arctan t; have hcos : 0 < Real.cos θ := Real.cos_arctan_pos t
  have hsin : Real.sin θ = t * Real.cos θ := by
    rw [← Real.tan_arctan t, Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos.ne']
  have he1 : Complex.exp ((θ : ℂ) * Complex.I) = (Real.cos θ : ℂ) * (1 + Complex.I * (t : ℂ)) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hsin]; push_cast; ring
  have he2 : Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) =
      (Real.cos θ : ℂ) * (1 - Complex.I * (t : ℂ)) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      hsin]; push_cast; ring
  rw [show 2 * Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I - ((-θ : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.exp_sub, he1, he2, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hcos.ne')]

/-- **Even-Cayley and Real-$L^1$-Logarithm Factorization**: if `c > 0`, `g : ℝ → ℝ` is integrable,
and `w(t) = c + ∫ x, exp(i t x) g(x)` satisfies `w 0 = 1` and `∀ t, w t ≠ 0`, then there exist
`k : ℤ` and an integrable real function `ψ : ℝ → ℝ` such that
`w(t) = ((1 + i t) / (1 - i t))^(2 k) * exp (∫ x, (exp(i t x) - 1) ψ(x))` for all `t : ℝ`. -/
theorem exists_even_cayley_and_l1_log {c : ℝ} (hc : 0 < c) {g : ℝ → ℝ} (hg : Integrable g volume)
    (hw0 : (c : ℂ) +
      ∫ x : ℝ, Complex.exp (Complex.I * ((0 : ℝ) : ℂ) * (x : ℂ)) * (g x : ℂ) = 1)
    (hwnz : ∀ t : ℝ,
      (c : ℂ) + ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (g x : ℂ) ≠ 0) :
    ∃ (k : ℤ) (ψ : ℝ → ℝ), Integrable ψ volume ∧ ∀ t : ℝ,
      (c : ℂ) + ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (g x : ℂ) =
        ((1 + Complex.I * (t : ℂ)) / (1 - Complex.I * (t : ℂ))) ^ (2 * k) *
          Complex.exp
            (∫ x : ℝ, (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - 1) * (ψ x : ℂ)) := by
  have hgC : Integrable (fun x : ℝ ↦ (g x : ℂ)) μ₀ := Complex.ofRealCLM.integrable_comp hg
  let x₀ : UnitalL1 := ⟨(c : ℂ), hgC.toL1 (fun x : ℝ ↦ (g x : ℂ))⟩
  let w : ℝ → ℂ := fun t ↦
    (c : ℂ) + ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (g x : ℂ)
  have hfx₀ (t : ℝ) : fourierHom t x₀ = w t := by
    simp only [fourierHom_apply, x₀, w, add_right_inj]; refine integral_congr_ae ?_
    filter_upwards [hgC.coeFn_toL1] with x hx; exact congrArg _ hx
  have hw_cont : Continuous w := by simpa only [hfx₀] using continuous_fourierHom_eval x₀
  have hw_lim : Tendsto w (cocompact ℝ) (𝓝 (c : ℂ)) := by
    simpa only [hfx₀, augHom_apply] using tendsto_fourierHom_cocompact x₀
  have hw_symm (t : ℝ) : w (-t) = star (w t) := by
    dsimp only [w]; rw [star_add, Complex.star_def, Complex.conj_ofReal, ← integral_conj]; congr 1
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]; congr 2; simp [mul_assoc]
  obtain ⟨L_raw, hL_raw_cont, hL_raw_exp⟩ := Complex.exists_continuousOn_eqOn_exp_comp
    (U := (univ : Set ℝ)) (Convex.isSimplyConnected convex_univ univ_nonempty) isOpen_univ
    hw_cont.continuousOn (by rintro ⟨t, _, ht⟩; exact hwnz t ht)
  let L₀ : ℝ → ℂ := fun t ↦ L_raw t - L_raw 0
  have hL₀_cont : Continuous L₀ := (continuousOn_univ.mp hL_raw_cont).sub continuous_const
  have hexp0 : Complex.exp (L_raw 0) = 1 := (hL_raw_exp (mem_univ 0)).trans hw0
  have hL₀_exp (t : ℝ) : Complex.exp (L₀ t) = w t := by
    dsimp only [L₀]; rw [Complex.exp_sub, hexp0, div_one]; exact hL_raw_exp (mem_univ t)
  have hL₀_symm (t : ℝ) : L₀ (-t) = star (L₀ t) := sub_eq_zero.mp <|
    eq_zero_of_continuous_exp_eq_one (f := fun s ↦ L₀ (-s) - star (L₀ s))
      ((hL₀_cont.comp continuous_neg).sub (continuous_star.comp hL₀_cont)) (by simp [L₀])
      (fun s ↦ by
        rw [Complex.exp_sub, hL₀_exp (-s), Complex.star_def, Complex.exp_conj, hL₀_exp s,
          hw_symm s, ← Complex.star_def, div_self (star_ne_zero.mpr (hwnz s))]) t
  have hw_top : Tendsto w atTop (𝓝 (c : ℂ)) := by
    rw [cocompact_eq_atBot_atTop] at hw_lim; exact (tendsto_sup.mp hw_lim).2
  have hc_slit : (c : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hc
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (hw_top.eventually (Complex.isOpen_slitPlane.mem_nhds hc_slit))
  have hlog_exp_T (t : ℝ) : Complex.exp (L₀ t - Complex.log (w t)) = 1 := by
    rw [Complex.exp_sub, hL₀_exp t, Complex.exp_log (hwnz t), div_self (hwnz t)]
  obtain ⟨k, hk_T⟩ := Complex.exp_eq_one_iff.mp (hlog_exp_T T)
  have hL₀_eq_on_Ici (t : ℝ) (ht : T ≤ t) :
      L₀ t - Complex.log (w t) = (k : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    let δ : ℝ → ℂ := fun s ↦ L₀ (T + |s|) - Complex.log (w (T + |s|)) - (L₀ T - Complex.log (w T))
    have hδ_cont : Continuous δ :=
      ((hL₀_cont.comp (continuous_const.add continuous_abs)).sub
        (Continuous.clog (hw_cont.comp (continuous_const.add continuous_abs))
          fun s ↦ hT (T + |s|) (by linarith [abs_nonneg s]))).sub continuous_const
    have hδ0 := eq_zero_of_continuous_exp_eq_one hδ_cont (by simp [δ])
      (fun s ↦ by simp only [δ]; rw [Complex.exp_sub, hlog_exp_T, hlog_exp_T, div_one]) (t - T)
    dsimp only [δ] at hδ0
    rw [show T + |t - T| = t by rw [abs_of_nonneg (sub_nonneg.mpr ht)]; ring, hk_T] at hδ0
    exact sub_eq_zero.mp hδ0
  have hL₀_top :
      Tendsto L₀ atTop (𝓝 ((Real.log c : ℂ) + (k : ℂ) * (2 * ↑Real.pi * Complex.I))) := by
    have hlog_top : Tendsto (fun t : ℝ ↦ Complex.log (w t)) atTop (𝓝 (Real.log c : ℂ)) := by
      rw [Complex.ofReal_log hc.le]; exact (continuousAt_clog hc_slit).tendsto.comp hw_top
    refine (hlog_top.add_const _).congr' ?_
    filter_upwards [eventually_ge_atTop T] with t ht; rw [← hL₀_eq_on_Ici t ht]; ring
  have hL₀_bot :
      Tendsto L₀ atBot (𝓝 ((Real.log c : ℂ) - (k : ℂ) * (2 * ↑Real.pi * Complex.I))) := by
    have hneg := continuous_star.continuousAt.tendsto.comp (hL₀_top.comp tendsto_neg_atBot_atTop)
    rw [show star ((Real.log c : ℂ) + (k : ℂ) * (2 * ↑Real.pi * Complex.I)) =
      (Real.log c : ℂ) - (k : ℂ) * (2 * ↑Real.pi * Complex.I) by simp [sub_eq_add_neg, mul_assoc]]
      at hneg
    exact hneg.congr fun t ↦ by dsimp only [Function.comp_apply]; rw [← hL₀_symm (-t), neg_neg]
  let H : ℝ → ℂ := fun t ↦ L₀ t - 4 * (k : ℂ) * Complex.I * (Real.arctan t : ℂ)
  have hH_cont : Continuous H :=
    hL₀_cont.sub (continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_arctan))
  have hH_lim : Tendsto H (cocompact ℝ) (𝓝 (Real.log c : ℂ)) := by
    rw [cocompact_eq_atBot_atTop, tendsto_sup]
    have harc_bot := (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_nhdsWithin_iff.mp Real.tendsto_arctan_atBot).1).const_mul (4 * (k : ℂ) * Complex.I)
    have harc_top := (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_nhdsWithin_iff.mp Real.tendsto_arctan_atTop).1).const_mul (4 * (k : ℂ) * Complex.I)
    refine ⟨?_, ?_⟩
    · have hb := hL₀_bot.sub harc_bot
      rwa [show ((Real.log c : ℂ) - (k : ℂ) * (2 * ↑Real.pi * Complex.I)) -
          4 * (k : ℂ) * Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ) = (Real.log c : ℂ) by
        push_cast; ring] at hb
    · have ht := hL₀_top.sub harc_top
      rwa [show ((Real.log c : ℂ) + (k : ℂ) * (2 * ↑Real.pi * Complex.I)) -
          4 * (k : ℂ) * Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = (Real.log c : ℂ) by
        push_cast; ring] at ht
  let u : UnitalL1 := x₀ * ↑(cayleyUnit ^ (-(2 * k)))
  have haug_u : augHom u = Complex.exp (Real.log c : ℂ) := by
    have hpow : (-1 : ℂ) ^ (-(2 * k)) = 1 := by
      rw [zpow_neg, zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, inv_one]
    dsimp only [u]; rw [map_mul, map_cayleyUnit_zpow, augHom_cayleyElem, hpow, mul_one,
      augHom_apply, ← Complex.ofReal_exp, Real.exp_log hc]
  have hfourier_u (t : ℝ) : fourierHom t u = Complex.exp (H t) := by
    have hcay_pow : ((1 + Complex.I * (t : ℂ)) / (1 - Complex.I * (t : ℂ))) ^ (-(2 * k)) =
        Complex.exp (-(4 * (k : ℂ) * Complex.I * (Real.arctan t : ℂ))) := by
      rw [← exp_two_I_mul_arctan t, ← Complex.exp_intCast_mul]; congr 1; push_cast; ring
    dsimp only [u, H]; rw [map_mul, map_cayleyUnit_zpow, fourierHom_cayleyElem, hfx₀, hcay_pow,
      ← hL₀_exp, ← Complex.exp_add, sub_eq_add_neg]
  obtain ⟨z, hz⟩ := exists_exp_eq_of_continuous_log hH_cont hH_lim haug_u hfourier_u
  let ζ : ℂ := fourierHom 0 z
  have hexp_ζ : Complex.exp ζ = 1 := by
    have h0 := congrArg (fourierHom 0) hz
    rw [← fourierChar_apply, char_exp, fourierChar_apply] at h0; dsimp only [u] at h0
    rw [map_mul, map_cayleyUnit_zpow, fourierHom_cayleyElem, hfx₀ 0] at h0
    dsimp only [w] at h0; rw [hw0] at h0; simpa [ζ] using h0
  let z₁ : UnitalL1 := z - algebraMap ℂ UnitalL1 ζ
  have hz₁_exp : NormedSpace.exp z₁ = u := by
    have hcont_alg : Continuous (algebraMap ℂ UnitalL1) :=
      (continuous_id.smul continuous_const).congr fun c ↦ (Algebra.algebraMap_eq_smul_one c).symm
    dsimp only [z₁]
    rw [sub_eq_add_neg, ← map_neg, NormedSpace.exp_add_of_commute (Commute.all z _),
      hz, ← NormedSpace.map_exp (algebraMap ℂ UnitalL1) hcont_alg (-ζ), ← Complex.exp_eq_exp_ℂ,
      Complex.exp_neg, hexp_ζ, inv_one, map_one, mul_one]
  have hz₁_zero : fourierHom 0 z₁ = 0 := by simp [z₁, ζ]
  have hscalar_z₁ : z₁.scalar = -∫ x : ℝ, z₁.func x := by
    have h0 := hz₁_zero
    simp only [fourierHom_apply, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
      one_mul] at h0
    exact eq_neg_of_add_eq_zero_left h0
  let q : ℝ → ℂ := fun t ↦ fourierHom t z₁
  have hq_exp (t : ℝ) : Complex.exp (q t) = fourierHom t u := by
    rw [← hz₁_exp, ← fourierChar_apply, char_exp, fourierChar_apply]
  have hu_symm (t : ℝ) : fourierHom (-t) u = star (fourierHom t u) := by
    dsimp only [u]; rw [map_mul, map_mul, map_cayleyUnit_zpow, map_cayleyUnit_zpow,
      fourierHom_cayleyElem, fourierHom_cayleyElem, hfx₀, hfx₀, hw_symm, star_mul', star_zpow₀]
    congr 2; simp [sub_eq_add_neg]
  have hq_symm (t : ℝ) : star (q (-t)) = q t := sub_eq_zero.mp <|
    eq_zero_of_continuous_exp_eq_one (f := fun s ↦ star (q (-s)) - q s)
      ((continuous_star.comp ((continuous_fourierHom_eval z₁).comp continuous_neg)).sub
        (continuous_fourierHom_eval z₁))
      (by dsimp only [q]; rw [neg_zero, hz₁_zero, star_zero, sub_zero])
      (fun s ↦ by
        rw [Complex.exp_sub, Complex.star_def, Complex.exp_conj, hq_exp (-s), hq_exp s,
          hu_symm s, ← Complex.star_def, star_star,
          div_self (by rw [hfourier_u]; exact Complex.exp_ne_zero _)]) t
  let ψ : ℝ → ℝ := fun x ↦ (z₁.func x).re
  refine ⟨k, ψ, Complex.reCLM.integrable_comp (L1.integrable_coeFn z₁.func), fun t ↦ ?_⟩
  have hq_int (s : ℝ) :
      q s = ∫ x : ℝ, (Complex.exp (Complex.I * (s : ℂ) * (x : ℂ)) - 1) * z₁.func x := by
    dsimp only [q]; rw [fourierHom_apply, hscalar_z₁]
    have hsub := integral_sub (integrable_exp_I_mul_lp s z₁.func) (L1.integrable_coeFn z₁.func)
    simp only [sub_mul, one_mul]; rw [hsub]; ring
  have hψ_eq : (∫ x : ℝ, (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - 1) * (ψ x : ℂ)) = q t := by
    have hconj_int : (∫ x : ℝ, (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - 1) *
        star (z₁.func x)) = star (q (-t)) := by
      rw [hq_int (-t), Complex.star_def, ← integral_conj]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
      rw [map_mul, map_sub, map_one, ← Complex.exp_conj]; congr 3; simp [mul_assoc]
    have hre_split : (fun x : ℝ ↦ (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - 1) * (ψ x : ℂ)) =
        fun x : ℝ ↦ (1 / 2 : ℂ) * ((Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - 1) * z₁.func x +
          (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - 1) * star (z₁.func x)) := by
      ext x; dsimp only [ψ]
      rw [show ((z₁.func x).re : ℂ) = (z₁.func x + star (z₁.func x)) / 2 by
        apply Complex.ext <;> simp]; ring
    have hint_sub (s : ℝ) : Integrable
        (fun x : ℝ ↦ (Complex.exp (Complex.I * (s : ℂ) * (x : ℂ)) - 1) * z₁.func x) μ₀ :=
      ((integrable_exp_I_mul_lp s z₁.func).sub (L1.integrable_coeFn z₁.func)).congr
        (ae_of_all _ fun x ↦ by simp [sub_mul])
    have hint2 : Integrable
        (fun x : ℝ ↦ (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - 1) * star (z₁.func x)) μ₀ := by
      refine ((RCLike.conjCLE (K := ℂ)).toContinuousLinearMap.integrable_comp
        (hint_sub (-t))).congr (ae_of_all _ fun x ↦ ?_)
      dsimp only [ContinuousLinearEquiv.coe_coe, RCLike.conjCLE_apply]
      rw [map_mul, map_sub, map_one, ← Complex.exp_conj]; congr 3; simp [mul_assoc]
    rw [hre_split, integral_const_mul, integral_add (hint_sub t) hint2, ← hq_int t, hconj_int,
      hq_symm t]; ring
  rw [hψ_eq, hq_exp t]
  have hx₀_eq : x₀ = u * ↑(cayleyUnit ^ (2 * k)) := by
    simp only [u, mul_assoc, ← Units.val_mul, zpow_neg, inv_mul_cancel, Units.val_one, mul_one]
  calc w t = fourierHom t x₀ := (hfx₀ t).symm
    _ = fourierHom t u * fourierHom t (↑(cayleyUnit ^ (2 * k))) := by rw [hx₀_eq, map_mul]
    _ = ((1 + Complex.I * (t : ℂ)) / (1 - Complex.I * (t : ℂ))) ^ (2 * k) * fourierHom t u := by
      rw [map_cayleyUnit_zpow, fourierHom_cayleyElem, mul_comm]

/-! ### Positive and negative sharpness witnesses -/

/-- Positive non-vacuity witness: for `c = 2` and the symmetric Laplace kernel
`g x = -(1 / 2) * exp(-|x|)`, the hypotheses of `exists_even_cayley_and_l1_log` hold and every
resulting real logarithm kernel `ψ` is not almost-everywhere zero. -/
theorem exists_nontrivial_l1_log_two_sub_laplace :
    let g : ℝ → ℝ := fun x ↦ -(1 / 2 : ℝ) * Real.exp (-|x|)
    Integrable g volume ∧
      ((((2 : ℝ) : ℂ) +
        ∫ x : ℝ, Complex.exp (Complex.I * ((0 : ℝ) : ℂ) * (x : ℂ)) * (g x : ℂ)) = 1) ∧
      (∃ (k : ℤ) (ψ : ℝ → ℝ), Integrable ψ volume ∧ ¬(ψ =ᵐ[volume] 0) ∧ ∀ t : ℝ,
        ((2 : ℝ) : ℂ) + ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (g x : ℂ) =
          ((1 + Complex.I * (t : ℂ)) / (1 - Complex.I * (t : ℂ))) ^ (2 * k) *
            Complex.exp
              (∫ x : ℝ, (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - 1) * (ψ x : ℂ))) := by
  intro g; let negE : ℝ → ℂ := fun x ↦ posExpFun (-x)
  have hnegE_int : Integrable negE μ₀ := integrable_posExpFun.comp_neg
  have hnegE_ft (t : ℝ) :
      ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * negE x =
        (1 + Complex.I * (t : ℂ))⁻¹ := by
    rw [← integral_neg_eq_self
      (fun x : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * negE x) μ₀]
    simpa [negE, sub_eq_add_neg, mul_assoc] using integral_exp_mul_posExpFun (-t)
  have hg_ae (t : ℝ) :
      (fun x : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (g x : ℂ)) =ᵐ[μ₀]
        fun x : ℝ ↦ (-(1 / 2 : ℂ)) * (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * posExpFun x +
          Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * negE x) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx0
    rcases lt_trichotomy x 0 with hneg | rfl | hpos
    · simp only [g, negE, posExpFun, not_lt.mpr hneg.le, ↓reduceIte, mul_zero, zero_add,
        neg_pos.mpr hneg, abs_of_neg hneg, neg_neg, Complex.ofReal_mul, Complex.ofReal_neg,
        Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_exp]; ring
    · exact absurd rfl hx0
    · simp only [g, negE, posExpFun, hpos, ↓reduceIte, not_lt.mpr (neg_nonpos.mpr hpos.le),
        mul_zero, add_zero, abs_of_pos hpos, Complex.ofReal_mul, Complex.ofReal_neg,
        Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_exp]; ring
  have hg_int : Integrable g μ₀ := by
    have h0 := hg_ae 0
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul] at h0
    simpa using Complex.reCLM.integrable_comp
      (((integrable_posExpFun.add hnegE_int).const_mul (-(1 / 2 : ℂ))).congr h0.symm)
  have hw_rat (t : ℝ) : ((2 : ℝ) : ℂ) +
      ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (g x : ℂ) =
      (((1 + 2 * t ^ 2 : ℝ) : ℂ)) / (((1 + t ^ 2 : ℝ) : ℂ)) := by
    rw [integral_congr_ae (hg_ae t), integral_const_mul,
      integral_add (integrable_exp_I_mul t integrable_posExpFun) (integrable_exp_I_mul t hnegE_int),
      integral_exp_mul_posExpFun, hnegE_ft]
    have h1 : 1 - Complex.I * (t : ℂ) ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp at this
    have h2 : 1 + Complex.I * (t : ℂ) ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp at this
    have h3 : (1 : ℂ) + (t : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (by positivity : (1 : ℝ) + t ^ 2 ≠ 0)
    push_cast; field_simp [h1, h2, h3]; ring_nf; rw [Complex.I_sq]; ring
  have hw0 : ((2 : ℝ) : ℂ) +
      ∫ x : ℝ, Complex.exp (Complex.I * ((0 : ℝ) : ℂ) * (x : ℂ)) * (g x : ℂ) = 1 := by
    rw [hw_rat 0]; norm_num
  have hwnz (t : ℝ) : ((2 : ℝ) : ℂ) +
      ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (g x : ℂ) ≠ 0 := by
    rw [hw_rat t]; exact div_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
      (Complex.ofReal_ne_zero.mpr (by positivity))
  obtain ⟨k, ψ, hψ_int, hrep⟩ := exists_even_cayley_and_l1_log two_pos hg_int hw0 hwnz
  refine ⟨hg_int, hw0, k, ψ, hψ_int, fun hψ0 ↦ ?_, hrep⟩
  have h1 := hrep 1
  have hint0 : (∫ x : ℝ, (Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * (x : ℂ)) - 1) * (ψ x : ℂ)) = 0 :=
    integral_eq_zero_of_ae (by filter_upwards [hψ0] with x hx; simp [hx])
  have hlhs : ((2 : ℝ) : ℂ) +
      ∫ x : ℝ, Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * (x : ℂ)) * (g x : ℂ) = (3 / 2 : ℂ) := by
    rw [hw_rat 1]; norm_num
  rw [hlhs, hint0, Complex.exp_zero, mul_one] at h1; have hn := congrArg norm h1
  rw [norm_zpow, norm_div (1 + Complex.I * ((1 : ℝ) : ℂ)), show 1 - Complex.I * ((1 : ℝ) : ℂ) =
      star (1 + Complex.I * ((1 : ℝ) : ℂ)) by simp [sub_eq_add_neg], norm_star,
    div_self (norm_ne_zero_iff.mpr fun h0 ↦ by have := congrArg Complex.re h0; simp at this),
    one_zpow] at hn
  norm_num at hn

/-- Negative sharpness witness (`c = -1 < 0`): the odd Cayley phase `(1 + i t) / (1 - i t)` equals
`fourierHom t cayleyElem` (`w 0 = 1`, `∀ t, w t ≠ 0`, real integrable kernel), yet admits no
representation with an even Cayley exponent `2 * k` and integrable `ψ : ℝ → ℝ`. -/
theorem not_exists_even_cayley_and_l1_log_cayley :
    ¬ ∃ (k : ℤ) (ψ : ℝ → ℝ), Integrable ψ volume ∧ ∀ t : ℝ,
      (1 + Complex.I * (t : ℂ)) / (1 - Complex.I * (t : ℂ)) =
        ((1 + Complex.I * (t : ℂ)) / (1 - Complex.I * (t : ℂ))) ^ (2 * k) *
          Complex.exp
            (∫ x : ℝ, (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - 1) * (ψ x : ℂ)) := by
  rintro ⟨k, ψ, hψ, hrep⟩
  have hψC : Integrable (fun x : ℝ ↦ (ψ x : ℂ)) μ₀ := Complex.ofRealCLM.integrable_comp hψ
  let ψC : UnitalL1 := ⟨-∫ x : ℝ, (ψ x : ℂ), hψC.toL1 (fun x : ℝ ↦ (ψ x : ℂ))⟩
  have hfourier_ψC (t : ℝ) :
      fourierHom t ψC = ∫ x : ℝ, (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - 1) * (ψ x : ℂ) := by
    simp only [fourierHom_apply, ψC]
    have hae : (∫ u : ℝ, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) *
          (hψC.toL1 (fun x : ℝ ↦ (ψ x : ℂ))) u) =
        ∫ u : ℝ, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) * (ψ u : ℂ) := by
      refine integral_congr_ae ?_; filter_upwards [hψC.coeFn_toL1] with u hu; exact congrArg _ hu
    rw [hae]; simp only [sub_mul, one_mul]; rw [integral_sub (integrable_exp_I_mul t hψC) hψC]; ring
  have hlhs_lim : Tendsto (fun t : ℝ ↦ (1 + Complex.I * (t : ℂ)) / (1 - Complex.I * (t : ℂ)))
      (cocompact ℝ) (𝓝 (-1 : ℂ)) := by
    simpa only [fourierHom_cayleyElem, augHom_cayleyElem] using
      tendsto_fourierHom_cocompact cayleyElem
  let y : UnitalL1 := ↑(cayleyUnit ^ (2 * k)) * NormedSpace.exp ψC
  have hy_eval (t : ℝ) : fourierHom t y =
      ((1 + Complex.I * (t : ℂ)) / (1 - Complex.I * (t : ℂ))) ^ (2 * k) *
        Complex.exp (∫ x : ℝ, (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - 1) * (ψ x : ℂ)) := by
    dsimp only [y]; rw [map_mul, map_cayleyUnit_zpow, fourierHom_cayleyElem, ← fourierChar_apply,
      char_exp, fourierChar_apply, hfourier_ψC]
  have hy_aug : augHom y = ((Real.exp (-∫ x : ℝ, ψ x) : ℝ) : ℂ) := by
    have hpow : (-1 : ℂ) ^ (2 * k) = 1 := by
      rw [zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
    dsimp only [y]; rw [map_mul, map_cayleyUnit_zpow, augHom_cayleyElem, hpow, one_mul,
      ← augChar_apply, char_exp, augChar_apply, augHom_apply]; dsimp only [ψC]
    have hint_real : (∫ x : ℝ, (ψ x : ℂ)) = Complex.ofReal (∫ x : ℝ, ψ x) := by
      simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hψ
    rw [hint_real, ← Complex.ofReal_neg, Complex.ofReal_exp]
  have hrhs_lim : Tendsto
      (fun t : ℝ ↦ ((1 + Complex.I * (t : ℂ)) / (1 - Complex.I * (t : ℂ))) ^ (2 * k) *
        Complex.exp (∫ x : ℝ, (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - 1) * (ψ x : ℂ)))
      (cocompact ℝ) (𝓝 ((Real.exp (-∫ x : ℝ, ψ x) : ℝ) : ℂ)) := by
    simpa only [hy_eval, hy_aug] using tendsto_fourierHom_cocompact y
  have hre := congrArg Complex.re
    (tendsto_nhds_unique hlhs_lim (hrhs_lim.congr fun t ↦ (hrep t).symm))
  simp only [Complex.neg_re, Complex.one_re, Complex.ofReal_re] at hre
  linarith [Real.exp_pos (-∫ x : ℝ, ψ x)]

end UnitalL1

end MeasureTheory
