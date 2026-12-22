module

public import PaperLib.Analysis.Fourier.PeriodicSobolev.Operators
public import PaperLib.Analysis.Sobolev.TorusChannel
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Periodic Solenoidal Spaces and Scaled Torus Calculus

This module develops smooth periodic fields, physical-coordinate spatial partial derivatives
(`scaledTorusPartDeriv`, `smoothPeriodicDiv`, `periodicCurl2D`), and the divergence-free
zero-mean solenoidal Hilbert spaces `PeriodicSolenoidalL2 d L` ($H$),
`PeriodicSolenoidalSobolev d L s` ($V_s$), and `PeriodicSolenoidalH1 d L` ($V$) equipped with
the Dirichlet gradient inner product on the scaled $d$-dimensional periodic box $[0, L]^d$
modeled on `UnitAddTorus (Fin d)` with `UnitAddTorus.periodicBoxMeasure d L`.

## Main definitions and results

* `IsSmoothPeriodicTorus`, `scaledTorusPartDeriv`, `smoothPeriodicDiv`, `periodicCurl2D`:
  physical-space smoothness, partial derivatives, divergence, and 2D scalar curl with Fourier
  coefficient formulas and integration by parts (`integral_mul_scaledTorusPartDeriv`).
* `IsPeriodicDivFree`, `PeriodicSolenoidalL2`, `PeriodicSolenoidalSobolev`,
  `PeriodicSolenoidalH1`: closed solenoidal subspaces and the homogeneous $H^1$ Hilbert space,
  Poincaré bounds (`poincare_le`, `norm_toL2_le`), `toSobolevEquiv`, and `CompleteSpace`.

## References

* Dixi Wang, Cheng Yu, *Learning operators for identifying weak solutions to the Navier-Stokes
  equations*, arXiv:2306.10685 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Real

namespace UnitAddTorus

/-! ### 1. Smooth Periodic Fields and Spatial Partial Derivatives on `[0, L]^d` -/

section SmoothTorusCalculus

/-- Quotient projection from physical coordinates `x : Fin d → ℝ` on $[0, L]^d$ to the unit torus
`UnitAddTorus (Fin d)` via `i ↦ QuotientAddGroup.mk (x i / L)`. -/
def toScaledTorus (d : ℕ) (L : ℝ) (x : Fin d → ℝ) : UnitAddTorus (Fin d) :=
  fun i ↦ QuotientAddGroup.mk (x i / L)

/-- Definitional unfolding of `toScaledTorus`. -/
theorem toScaledTorus_def (d : ℕ) (L : ℝ) :
    toScaledTorus d L = fun (x : Fin d → ℝ) i ↦ QuotientAddGroup.mk (x i / L) := by rfl

@[simp, grind =]
theorem toScaledTorus_apply (d : ℕ) (L : ℝ) (x : Fin d → ℝ) (i : Fin d) :
    toScaledTorus d L x i = QuotientAddGroup.mk (x i / L) := by rfl

/-- Smoothness predicate on `UnitAddTorus (Fin d)`: a map `f : UnitAddTorus (Fin d) → E` is smooth
periodic of period `L` if its physical-space lift `x ↦ f (toScaledTorus d L x)` is $C^\infty$. -/
def IsSmoothPeriodicTorus (d : ℕ) (L : ℝ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : UnitAddTorus (Fin d) → E) : Prop :=
  ContDiff ℝ ∞ (fun x : Fin d → ℝ ↦ f (toScaledTorus d L x))

/-- Definitional unfolding of `IsSmoothPeriodicTorus`. -/
theorem isSmoothPeriodicTorus_def (d : ℕ) (L : ℝ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : UnitAddTorus (Fin d) → E) :
    IsSmoothPeriodicTorus d L f ↔
      ContDiff ℝ ∞ (fun x : Fin d → ℝ ↦ f (toScaledTorus d L x)) := by rfl

/-- Characterization of `IsSmoothPeriodicTorus`. -/
theorem isSmoothPeriodicTorus_iff (d : ℕ) (L : ℝ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : UnitAddTorus (Fin d) → E) :
    IsSmoothPeriodicTorus d L f ↔
      ContDiff ℝ ∞ (fun x : Fin d → ℝ ↦ f (toScaledTorus d L x)) := by rfl

/-- Equivalence between `IsSmoothPeriodicTorus d L f` and smoothness of the unit-torus lift
`TauCeti.UnitAddTorus.torusLift f` whenever `L ≠ 0`. -/
theorem isSmoothPeriodicTorus_iff_contDiff_torusLift {d : ℕ} {L : ℝ} (hL : L ≠ 0)
    (f : UnitAddTorus (Fin d) → ℝ) :
    IsSmoothPeriodicTorus d L f ↔ ContDiff ℝ ∞ (TauCeti.UnitAddTorus.torusLift f) := by
  have hcomp₁ : (fun x : Fin d → ℝ ↦ f (toScaledTorus d L x)) =
      (TauCeti.UnitAddTorus.torusLift f) ∘
        (L⁻¹ • ContinuousLinearMap.id ℝ (Fin d → ℝ)) := by
    ext x
    rw [Function.comp_apply, TauCeti.UnitAddTorus.torusLift_apply]
    congr 1; funext i
    rw [toScaledTorus_apply, smul_apply, ContinuousLinearMap.id_apply,
      Pi.smul_apply, smul_eq_mul, inv_mul_eq_div]
  have hcomp₂ : TauCeti.UnitAddTorus.torusLift f =
      (fun x : Fin d → ℝ ↦ f (toScaledTorus d L x)) ∘
        (L • ContinuousLinearMap.id ℝ (Fin d → ℝ)) := by
    ext y
    rw [Function.comp_apply, TauCeti.UnitAddTorus.torusLift_apply]
    congr 1; funext i
    rw [toScaledTorus_apply, smul_apply, ContinuousLinearMap.id_apply,
      Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hL]
  rw [isSmoothPeriodicTorus_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [hcomp₂]
    exact h.comp (L • ContinuousLinearMap.id ℝ (Fin d → ℝ)).contDiff
  · rw [hcomp₁]
    exact h.comp (L⁻¹ • ContinuousLinearMap.id ℝ (Fin d → ℝ)).contDiff

/-- Any smooth periodic function on `[0, L]^d` (`L ≠ 0`) has a $C^1$ unit-torus lift. -/
theorem IsSmoothPeriodicTorus.contDiff_one_torusLift {d : ℕ} {L : ℝ} (hL : L ≠ 0)
    {f : UnitAddTorus (Fin d) → ℝ} (hf : IsSmoothPeriodicTorus d L f) :
    ContDiff ℝ 1 (TauCeti.UnitAddTorus.torusLift f) :=
  ((isSmoothPeriodicTorus_iff_contDiff_torusLift hL f).1 hf).of_le (by simp)

/-- Any smooth periodic function on `[0, L]^d` (`L ≠ 0`) is continuous on
`UnitAddTorus (Fin d)`. -/
theorem IsSmoothPeriodicTorus.continuous {d : ℕ} {L : ℝ} (hL : L ≠ 0)
    {f : UnitAddTorus (Fin d) → ℝ} (hf : IsSmoothPeriodicTorus d L f) : Continuous f :=
  TauCeti.UnitAddTorus.continuous_of_contDiff_torusLift (hf.contDiff_one_torusLift hL)

/-- Physical-coordinate partial derivative $\partial_{x_i} g = L^{-1} \partial_{z_i} g$ on the
scaled torus $[0, L]^d$ modeled by `UnitAddTorus (Fin d)`. -/
def scaledTorusPartDeriv (d : ℕ) (L : ℝ) (g : UnitAddTorus (Fin d) → ℝ) (i : Fin d)
    (z : UnitAddTorus (Fin d)) : ℝ :=
  L⁻¹ * TauCeti.UnitAddTorus.torusPartDeriv g i z

/-- Definitional unfolding of `scaledTorusPartDeriv`. -/
theorem scaledTorusPartDeriv_def (d : ℕ) (L : ℝ) (g : UnitAddTorus (Fin d) → ℝ) (i : Fin d) :
    scaledTorusPartDeriv d L g i = fun z ↦ L⁻¹ * TauCeti.UnitAddTorus.torusPartDeriv g i z := by
  rfl

/-- Pointwise evaluation of `scaledTorusPartDeriv`. -/
@[simp, grind =]
theorem scaledTorusPartDeriv_apply (d : ℕ) (L : ℝ) (g : UnitAddTorus (Fin d) → ℝ) (i : Fin d)
    (z : UnitAddTorus (Fin d)) :
    scaledTorusPartDeriv d L g i z = L⁻¹ * TauCeti.UnitAddTorus.torusPartDeriv g i z := by
  rfl

/-- Continuity of `scaledTorusPartDeriv` when `torusLift g` is $C^1$. -/
theorem continuous_scaledTorusPartDeriv {d : ℕ} (L : ℝ) {g : UnitAddTorus (Fin d) → ℝ}
    (hg : ContDiff ℝ 1 (TauCeti.UnitAddTorus.torusLift g)) (i : Fin d) :
    Continuous (scaledTorusPartDeriv d L g i) :=
  continuous_const.mul (TauCeti.UnitAddTorus.continuous_torusPartDeriv hg i)

/-- Continuity of `scaledTorusPartDeriv` for smooth periodic functions when `L ≠ 0`. -/
theorem IsSmoothPeriodicTorus.continuous_scaledTorusPartDeriv {d : ℕ} {L : ℝ} (hL : L ≠ 0)
    {g : UnitAddTorus (Fin d) → ℝ} (hg : IsSmoothPeriodicTorus d L g) (i : Fin d) :
    Continuous (scaledTorusPartDeriv d L g i) :=
  UnitAddTorus.continuous_scaledTorusPartDeriv L (hg.contDiff_one_torusLift hL) i

/-- Product rule for `scaledTorusPartDeriv`. -/
theorem scaledTorusPartDeriv_mul {d : ℕ} (L : ℝ) {f g : UnitAddTorus (Fin d) → ℝ}
    (hf : ContDiff ℝ 1 (TauCeti.UnitAddTorus.torusLift f))
    (hg : ContDiff ℝ 1 (TauCeti.UnitAddTorus.torusLift g)) (i : Fin d)
    (z : UnitAddTorus (Fin d)) :
    scaledTorusPartDeriv d L (fun w ↦ f w * g w) i z =
      scaledTorusPartDeriv d L f i z * g z + f z * scaledTorusPartDeriv d L g i z := by
  simp only [scaledTorusPartDeriv_apply, TauCeti.UnitAddTorus.torusPartDeriv_mul hf hg i z]
  ring

/-- Vanishing integral of a physical-coordinate partial derivative on `[0, L]^d`. -/
theorem integral_scaledTorusPartDeriv_eq_zero {d : ℕ} {L : ℝ} (hL : 0 ≤ L)
    {g : UnitAddTorus (Fin d) → ℝ} (hg : ContDiff ℝ 1 (TauCeti.UnitAddTorus.torusLift g))
    (i : Fin d) :
    ∫ z : UnitAddTorus (Fin d), scaledTorusPartDeriv d L g i z ∂(periodicBoxMeasure d L) = 0 := by
  rw [integral_periodicBoxMeasure_real hL]
  simp_rw [scaledTorusPartDeriv_apply]
  rw [integral_const_mul, TauCeti.UnitAddTorus.integral_torusPartDeriv_eq_zero hg i]
  ring

/-- Integration by parts for `scaledTorusPartDeriv` against `periodicBoxMeasure d L`. -/
theorem integral_mul_scaledTorusPartDeriv {d : ℕ} {L : ℝ} (hL : 0 ≤ L)
    {f g : UnitAddTorus (Fin d) → ℝ}
    (hf : ContDiff ℝ 1 (TauCeti.UnitAddTorus.torusLift f))
    (hg : ContDiff ℝ 1 (TauCeti.UnitAddTorus.torusLift g)) (i : Fin d) :
    ∫ z : UnitAddTorus (Fin d), f z * scaledTorusPartDeriv d L g i z ∂(periodicBoxMeasure d L) =
      -∫ z : UnitAddTorus (Fin d),
        scaledTorusPartDeriv d L f i z * g z ∂(periodicBoxMeasure d L) := by
  rw [integral_periodicBoxMeasure_real hL, integral_periodicBoxMeasure_real hL]
  have hL1 : (fun z ↦ f z * scaledTorusPartDeriv d L g i z) =
      fun z ↦ L⁻¹ * (f z * TauCeti.UnitAddTorus.torusPartDeriv g i z) := by
    ext z; simp only [scaledTorusPartDeriv_apply]; ring
  have hR1 : (fun z ↦ scaledTorusPartDeriv d L f i z * g z) =
      fun z ↦ L⁻¹ * (TauCeti.UnitAddTorus.torusPartDeriv f i z * g z) := by
    ext z; simp only [scaledTorusPartDeriv_apply]; ring
  rw [hL1, hR1, integral_const_mul, integral_const_mul,
    TauCeti.UnitAddTorus.integral_mul_torusPartDeriv hf hg i]
  ring

private theorem contDiff_torusLift_mFourier_re_im {d : ℕ} (k : Fin d → ℤ) :
    ContDiff ℝ ∞ (TauCeti.UnitAddTorus.torusLift fun z ↦ (mFourier k z).re) ∧
    ContDiff ℝ ∞ (TauCeti.UnitAddTorus.torusLift fun z ↦ (mFourier k z).im) := by
  have hre : TauCeti.UnitAddTorus.torusLift (fun z ↦ (mFourier k z).re) =
      fun y ↦ Real.cos (2 * Real.pi * ∑ j : Fin d, (k j : ℝ) * y j) := by
    ext y
    rw [TauCeti.UnitAddTorus.torusLift_apply, TauCeti.UnitAddTorus.mFourier_coe_apply]
    have harg : (2 * ↑Real.pi * I * ∑ j : Fin d, (k j : ℂ) * (y j : ℂ)) =
        ((2 * Real.pi * ∑ j : Fin d, (k j : ℝ) * y j : ℝ) : ℂ) * I := by
      push_cast; rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero]
    ring
  have him : TauCeti.UnitAddTorus.torusLift (fun z ↦ (mFourier k z).im) =
      fun y ↦ Real.sin (2 * Real.pi * ∑ j : Fin d, (k j : ℝ) * y j) := by
    ext y
    rw [TauCeti.UnitAddTorus.torusLift_apply, TauCeti.UnitAddTorus.mFourier_coe_apply]
    have harg : (2 * ↑Real.pi * I * ∑ j : Fin d, (k j : ℂ) * (y j : ℂ)) =
        ((2 * Real.pi * ∑ j : Fin d, (k j : ℝ) * y j : ℝ) : ℂ) * I := by
      push_cast; rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, zero_add]
    ring
  have hlin : ContDiff ℝ ∞ (fun y : Fin d → ℝ ↦ 2 * Real.pi * ∑ j : Fin d, (k j : ℝ) * y j) :=
    contDiff_const.mul (ContDiff.sum fun j _ ↦ contDiff_const.mul
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).contDiff)
  rw [hre, him]
  exact ⟨Real.contDiff_cos.comp hlin, Real.contDiff_sin.comp hlin⟩

private theorem torusPartDeriv_mFourier_re_im {d : ℕ} (k : Fin d → ℤ) (i : Fin d)
    (z : UnitAddTorus (Fin d)) :
    TauCeti.UnitAddTorus.torusPartDeriv (fun w ↦ (mFourier k w).re) i z =
      -(2 * Real.pi * (k i : ℝ)) * (mFourier k z).im ∧
    TauCeti.UnitAddTorus.torusPartDeriv (fun w ↦ (mFourier k w).im) i z =
      (2 * Real.pi * (k i : ℝ)) * (mFourier k z).re := by
  let α : ℂ := ((2 * Real.pi * (k i : ℝ) : ℝ) : ℂ) * I
  have hfun : (fun s : ℝ ↦ mFourier k (z + Pi.single i (s : UnitAddCircle))) =
      fun s : ℝ ↦ mFourier k z * cexp (α * (s : ℂ)) := by
    funext s
    rw [UnitAddTorus.mFourier_apply_add]
    have hsingle : (Pi.single i (s : UnitAddCircle) : UnitAddTorus (Fin d)) =
        fun j ↦ (((Pi.single i s : Fin d → ℝ) j : ℝ) : UnitAddCircle) := by
      ext j; by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    rw [hsingle, TauCeti.UnitAddTorus.mFourier_coe_apply]
    congr 1; congr 1
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (fun h ↦ absurd (Finset.mem_univ i) h)]
    simp only [Pi.single_eq_same, α]; push_cast; ring
  have hcoe : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
  have h1 : HasDerivAt (fun s : ℝ ↦ α * (s : ℂ)) α 0 := by
    simpa using hcoe.const_mul α
  have h2 : HasDerivAt (fun s : ℝ ↦ cexp (α * (s : ℂ)))
      (cexp (α * ((0 : ℝ) : ℂ)) * α) 0 :=
    (HasDerivAt.cexp h1).congr_deriv (by ring)
  have hexp : HasDerivAt (fun s : ℝ ↦ mFourier k (z + Pi.single i (s : UnitAddCircle)))
      (mFourier k z * α) 0 := by
    rw [hfun]
    simpa using h2.const_mul (mFourier k z)
  have hre : HasDerivAt
      (fun s : ℝ ↦ (mFourier k (z + Pi.single i (s : UnitAddCircle))).re)
      (mFourier k z * α).re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hexp
  have him : HasDerivAt
      (fun s : ℝ ↦ (mFourier k (z + Pi.single i (s : UnitAddCircle))).im)
      (mFourier k z * α).im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hexp
  rw [TauCeti.UnitAddTorus.torusPartDeriv_apply, TauCeti.UnitAddTorus.torusPartDeriv_apply]
  refine ⟨?_, ?_⟩
  · rw [hre.deriv]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, α]
    ring
  · rw [him.deriv]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, α]
    ring

/-- Cosine Fourier coefficients of `scaledTorusPartDeriv d L g i` for a $C^1$ torus function. -/
theorem torusCosCoeff_scaledTorusPartDeriv {d : ℕ} (L : ℝ) {g : UnitAddTorus (Fin d) → ℝ}
    (hg : ContDiff ℝ 1 (TauCeti.UnitAddTorus.torusLift g)) (i : Fin d) (k : Fin d → ℤ) :
    torusCosCoeff (scaledTorusPartDeriv d L g i) k =
      -(2 * Real.pi * (k i : ℝ) / L) * torusSinCoeff g k := by
  have hre_cd : ContDiff ℝ 1 (TauCeti.UnitAddTorus.torusLift fun z ↦ (mFourier (-k) z).re) :=
    (contDiff_torusLift_mFourier_re_im (-k)).1.of_le (by simp)
  rw [torusCosCoeff_def]
  simp_rw [scaledTorusPartDeriv_apply, smul_eq_mul]
  have hmul : (fun z : UnitAddTorus (Fin d) ↦
      (mFourier (-k) z).re * (L⁻¹ * TauCeti.UnitAddTorus.torusPartDeriv g i z)) =
      fun z ↦ L⁻¹ * ((mFourier (-k) z).re * TauCeti.UnitAddTorus.torusPartDeriv g i z) := by
    ext z; ring
  rw [hmul, integral_const_mul, TauCeti.UnitAddTorus.integral_mul_torusPartDeriv hre_cd hg i]
  have hd : (fun z : UnitAddTorus (Fin d) ↦
      TauCeti.UnitAddTorus.torusPartDeriv (fun w ↦ (mFourier (-k) w).re) i z * g z) =
      fun z ↦ (2 * Real.pi * (k i : ℝ)) * ((mFourier (-k) z).im * g z) := by
    ext z
    rw [(torusPartDeriv_mFourier_re_im (-k) i z).1]
    simp only [Pi.neg_apply, Int.cast_neg]
    ring
  have hsin : (∫ z : UnitAddTorus (Fin d), (mFourier (-k) z).im * g z) = torusSinCoeff g k := by
    rw [torusSinCoeff_def]
    simp_rw [smul_eq_mul]
  rw [hd, integral_const_mul, hsin]
  ring

/-- Sine Fourier coefficients of `scaledTorusPartDeriv d L g i` for a $C^1$ torus function. -/
theorem torusSinCoeff_scaledTorusPartDeriv {d : ℕ} (L : ℝ) {g : UnitAddTorus (Fin d) → ℝ}
    (hg : ContDiff ℝ 1 (TauCeti.UnitAddTorus.torusLift g)) (i : Fin d) (k : Fin d → ℤ) :
    torusSinCoeff (scaledTorusPartDeriv d L g i) k =
      (2 * Real.pi * (k i : ℝ) / L) * torusCosCoeff g k := by
  have him_cd : ContDiff ℝ 1 (TauCeti.UnitAddTorus.torusLift fun z ↦ (mFourier (-k) z).im) :=
    (contDiff_torusLift_mFourier_re_im (-k)).2.of_le (by simp)
  rw [torusSinCoeff_def]
  simp_rw [scaledTorusPartDeriv_apply, smul_eq_mul]
  have hmul : (fun z : UnitAddTorus (Fin d) ↦
      (mFourier (-k) z).im * (L⁻¹ * TauCeti.UnitAddTorus.torusPartDeriv g i z)) =
      fun z ↦ L⁻¹ * ((mFourier (-k) z).im * TauCeti.UnitAddTorus.torusPartDeriv g i z) := by
    ext z; ring
  rw [hmul, integral_const_mul, TauCeti.UnitAddTorus.integral_mul_torusPartDeriv him_cd hg i]
  have hd : (fun z : UnitAddTorus (Fin d) ↦
      TauCeti.UnitAddTorus.torusPartDeriv (fun w ↦ (mFourier (-k) w).im) i z * g z) =
      fun z ↦ -(2 * Real.pi * (k i : ℝ)) * ((mFourier (-k) z).re * g z) := by
    ext z
    rw [(torusPartDeriv_mFourier_re_im (-k) i z).2]
    simp only [Pi.neg_apply, Int.cast_neg]
    ring
  have hcos : (∫ z : UnitAddTorus (Fin d), (mFourier (-k) z).re * g z) = torusCosCoeff g k := by
    rw [torusCosCoeff_def]
    simp_rw [smul_eq_mul]
  rw [hd, integral_const_mul, hcos]
  ring

/-- Physical-coordinate divergence $\mathrm{div}\,u = \sum_{i} \partial_{x_i} u_i$ of a periodic
vector field on `[0, L]^d`. -/
def smoothPeriodicDiv (d : ℕ) (L : ℝ) (u : UnitAddTorus (Fin d) → Fin d → ℝ)
    (z : UnitAddTorus (Fin d)) : ℝ :=
  ∑ i : Fin d, scaledTorusPartDeriv d L (fun w ↦ u w i) i z

/-- Definitional unfolding of `smoothPeriodicDiv`. -/
theorem smoothPeriodicDiv_def (d : ℕ) (L : ℝ) (u : UnitAddTorus (Fin d) → Fin d → ℝ) :
    smoothPeriodicDiv d L u =
      fun z ↦ ∑ i : Fin d, scaledTorusPartDeriv d L (fun w ↦ u w i) i z := by rfl

/-- Pointwise evaluation of `smoothPeriodicDiv`. -/
@[simp, grind =]
theorem smoothPeriodicDiv_apply (d : ℕ) (L : ℝ) (u : UnitAddTorus (Fin d) → Fin d → ℝ)
    (z : UnitAddTorus (Fin d)) :
    smoothPeriodicDiv d L u z =
      ∑ i : Fin d, scaledTorusPartDeriv d L (fun w ↦ u w i) i z := by rfl

/-- Cosine Fourier coefficients of `smoothPeriodicDiv d L u`. -/
theorem torusCosCoeff_smoothPeriodicDiv {d : ℕ} (L : ℝ)
    {u : UnitAddTorus (Fin d) → Fin d → ℝ}
    (hu : ∀ i : Fin d, ContDiff ℝ 1 (TauCeti.UnitAddTorus.torusLift fun w ↦ u w i))
    (k : Fin d → ℤ) :
    torusCosCoeff (smoothPeriodicDiv d L u) k =
      -(2 * Real.pi / L) * ∑ i : Fin d, (k i : ℝ) * torusSinCoeff (fun w ↦ u w i) k := by
  have hint (i : Fin d) : Integrable (fun z : UnitAddTorus (Fin d) ↦
      (mFourier (-k) z).re • scaledTorusPartDeriv d L (fun w ↦ u w i) i z) volume :=
    ((Complex.continuous_re.comp (mFourier (-k)).continuous).smul
      (continuous_scaledTorusPartDeriv L (hu i) i)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  rw [torusCosCoeff_def]
  simp_rw [smoothPeriodicDiv_apply, Finset.smul_sum]
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint i]
  have hterm (i : Fin d) : ∫ z : UnitAddTorus (Fin d),
      (mFourier (-k) z).re • scaledTorusPartDeriv d L (fun w ↦ u w i) i z =
      -(2 * Real.pi / L) * ((k i : ℝ) * torusSinCoeff (fun w ↦ u w i) k) := by
    rw [← torusCosCoeff_def, torusCosCoeff_scaledTorusPartDeriv L (hu i) i k]
    ring
  simp_rw [hterm, ← Finset.mul_sum]

/-- Sine Fourier coefficients of `smoothPeriodicDiv d L u`. -/
theorem torusSinCoeff_smoothPeriodicDiv {d : ℕ} (L : ℝ)
    {u : UnitAddTorus (Fin d) → Fin d → ℝ}
    (hu : ∀ i : Fin d, ContDiff ℝ 1 (TauCeti.UnitAddTorus.torusLift fun w ↦ u w i))
    (k : Fin d → ℤ) :
    torusSinCoeff (smoothPeriodicDiv d L u) k =
      (2 * Real.pi / L) * ∑ i : Fin d, (k i : ℝ) * torusCosCoeff (fun w ↦ u w i) k := by
  have hint (i : Fin d) : Integrable (fun z : UnitAddTorus (Fin d) ↦
      (mFourier (-k) z).im • scaledTorusPartDeriv d L (fun w ↦ u w i) i z) volume :=
    ((Complex.continuous_im.comp (mFourier (-k)).continuous).smul
      (continuous_scaledTorusPartDeriv L (hu i) i)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  rw [torusSinCoeff_def]
  simp_rw [smoothPeriodicDiv_apply, Finset.smul_sum]
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint i]
  have hterm (i : Fin d) : ∫ z : UnitAddTorus (Fin d),
      (mFourier (-k) z).im • scaledTorusPartDeriv d L (fun w ↦ u w i) i z =
      (2 * Real.pi / L) * ((k i : ℝ) * torusCosCoeff (fun w ↦ u w i) k) := by
    rw [← torusSinCoeff_def, torusSinCoeff_scaledTorusPartDeriv L (hu i) i k]
    ring
  simp_rw [hterm, ← Finset.mul_sum]

/-- Two-dimensional scalar curl $\partial_{x_0} u_1 - \partial_{x_1} u_0$ on `[0, L]^2`. -/
def periodicCurl2D (L : ℝ) (u : UnitAddTorus (Fin 2) → Fin 2 → ℝ)
    (z : UnitAddTorus (Fin 2)) : ℝ :=
  scaledTorusPartDeriv 2 L (fun w ↦ u w 1) 0 z - scaledTorusPartDeriv 2 L (fun w ↦ u w 0) 1 z

/-- Definitional unfolding of `periodicCurl2D`. -/
theorem periodicCurl2D_def (L : ℝ) (u : UnitAddTorus (Fin 2) → Fin 2 → ℝ) :
    periodicCurl2D L u = fun z ↦
      scaledTorusPartDeriv 2 L (fun w ↦ u w 1) 0 z -
        scaledTorusPartDeriv 2 L (fun w ↦ u w 0) 1 z := by rfl

/-- Pointwise evaluation of `periodicCurl2D`. -/
@[simp, grind =]
theorem periodicCurl2D_apply (L : ℝ) (u : UnitAddTorus (Fin 2) → Fin 2 → ℝ)
    (z : UnitAddTorus (Fin 2)) :
    periodicCurl2D L u z =
      scaledTorusPartDeriv 2 L (fun w ↦ u w 1) 0 z -
        scaledTorusPartDeriv 2 L (fun w ↦ u w 0) 1 z := by rfl

/-- On the $2\pi$-periodic torus, `periodicFreqSq (2 * π) k` equals `∑ i, (k i : ℝ) ^ 2`. -/
@[simp]
theorem periodicFreqSq_twoPi {d : ℕ} (k : Fin d → ℤ) :
    periodicFreqSq (2 * Real.pi) k = ∑ i : Fin d, (k i : ℝ) ^ 2 := by
  rw [periodicFreqSq_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  rw [mul_div_cancel_left₀ _ hpi]

end SmoothTorusCalculus

/-! ### 2. Vector Periodic Sobolev and Solenoidal Hilbert Spaces `H`, `V`, `V_s` -/

section VectorSolenoidalSpaces

/-- Vector $L^2([0, L]^d; \mathbb{R}^d)$ Hilbert space with norm squared
`∑ i, ‖u.ofLp i‖²`. -/
abbrev PeriodicVecL2 (d : ℕ) (L : ℝ) : Type :=
  PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 (periodicBoxMeasure d L))

/-- Vector $H^s_{\mathrm{per}}([0, L]^d; \mathbb{R}^d)$ Hilbert space with norm squared
`∑ i, ‖u.ofLp i‖²`. -/
abbrev PeriodicVecSobolev (d : ℕ) (L : ℝ) (s : ℕ) : Type :=
  PiLp 2 (fun _ : Fin d ↦ PeriodicSobolev d L s)

/-- Continuous linear inclusion `PeriodicVecSobolev d L s →L[ℝ] PeriodicVecL2 d L`. -/
def periodicVecSobolevToL2 {d : ℕ} {L : ℝ} [Fact (0 < L)] {s : ℕ} :
    PeriodicVecSobolev d L s →L[ℝ] PeriodicVecL2 d L :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ WithLp.toLp 2 fun i ↦ PeriodicSobolev.toL2 (u.ofLp i)
      map_add' := fun u v ↦ by ext i; simp
      map_smul' := fun c u ↦ by ext i; simp }
    1 fun u ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul]
      have hsq : ‖(WithLp.toLp 2 fun i ↦ PeriodicSobolev.toL2 (u.ofLp i) :
          PeriodicVecL2 d L)‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact pow_le_pow_left₀ (norm_nonneg _) (PeriodicSobolev.norm_toL2_le (u.ofLp i)) 2
      nlinarith [norm_nonneg (WithLp.toLp 2 fun i ↦ PeriodicSobolev.toL2 (u.ofLp i) :
        PeriodicVecL2 d L), norm_nonneg u]

/-- Component evaluation of `periodicVecSobolevToL2`. -/
@[simp, grind =]
theorem periodicVecSobolevToL2_apply {d : ℕ} {L : ℝ} [Fact (0 < L)] {s : ℕ}
    (u : PeriodicVecSobolev d L s) (i : Fin d) :
    (periodicVecSobolevToL2 u).ofLp i = PeriodicSobolev.toL2 (u.ofLp i) := by rfl

/-- Componentwise Dirichlet inner product `∑ i, periodicGradInner d L (u_i) (v_i)`. -/
def periodicVecGradInner (d : ℕ) (L : ℝ) (u v : PeriodicVecSobolev d L 1) : ℝ :=
  ∑ i : Fin d, periodicGradInner d L (u.ofLp i) (v.ofLp i)

/-- Definitional unfolding of `periodicVecGradInner`. -/
theorem periodicVecGradInner_def (d : ℕ) (L : ℝ) (u v : PeriodicVecSobolev d L 1) :
    periodicVecGradInner d L u v =
      ∑ i : Fin d, periodicGradInner d L (u.ofLp i) (v.ofLp i) := by rfl

/-- Symmetry of `periodicVecGradInner`. -/
theorem periodicVecGradInner_symm (d : ℕ) (L : ℝ) (u v : PeriodicVecSobolev d L 1) :
    periodicVecGradInner d L u v = periodicVecGradInner d L v u :=
  Finset.sum_congr rfl fun i _ ↦ periodicGradInner_symm (u.ofLp i) (v.ofLp i)

/-- Componentwise Dirichlet energy `∑ i, periodicGradEnergy d L (u_i)`. -/
def periodicVecGradEnergy (d : ℕ) (L : ℝ) (u : PeriodicVecSobolev d L 1) : ℝ :=
  ∑ i : Fin d, periodicGradEnergy d L (u.ofLp i)

/-- Definitional unfolding of `periodicVecGradEnergy`. -/
theorem periodicVecGradEnergy_def (d : ℕ) (L : ℝ) (u : PeriodicVecSobolev d L 1) :
    periodicVecGradEnergy d L u =
      ∑ i : Fin d, periodicGradEnergy d L (u.ofLp i) := by rfl

/-- `periodicVecGradEnergy` equals `periodicVecGradInner d L u u`. -/
theorem periodicVecGradEnergy_eq_inner (d : ℕ) (L : ℝ) (u : PeriodicVecSobolev d L 1) :
    periodicVecGradEnergy d L u = periodicVecGradInner d L u u := by
  rw [periodicVecGradEnergy_def, periodicVecGradInner_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [periodicGradEnergy_def, periodicGradInner_def]
  simp_rw [sq]

/-- Nonnegativity of `periodicVecGradEnergy`. -/
theorem periodicVecGradEnergy_nonneg {d : ℕ} {L : ℝ} [Fact (0 < L)]
    (u : PeriodicVecSobolev d L 1) : 0 ≤ periodicVecGradEnergy d L u :=
  Finset.sum_nonneg fun i _ ↦ periodicGradEnergy_nonneg (u.ofLp i)

/-- Spectral solenoidal (zero-mean and divergence-free) predicate on `PeriodicVecL2 d L`: every
component has zero spatial mean and `∑_i k_i c_k(u_i) = ∑_i k_i s_k(u_i) = 0` for all
`k : Fin d → ℤ`. -/
def IsPeriodicDivFree (d : ℕ) {L : ℝ} (u : PeriodicVecL2 d L) : Prop :=
  (∀ i : Fin d, IsPeriodicZeroMean (u.ofLp i)) ∧
    ∀ k : Fin d → ℤ,
      (∑ i : Fin d, (k i : ℝ) * torusCosCoeff (u.ofLp i) k = 0) ∧
      (∑ i : Fin d, (k i : ℝ) * torusSinCoeff (u.ofLp i) k = 0)

/-- Definitional unfolding of `IsPeriodicDivFree`. -/
theorem isPeriodicDivFree_def (d : ℕ) {L : ℝ} (u : PeriodicVecL2 d L) :
    IsPeriodicDivFree d u ↔
      (∀ i : Fin d, IsPeriodicZeroMean (u.ofLp i)) ∧
        ∀ k : Fin d → ℤ,
          (∑ i : Fin d, (k i : ℝ) * torusCosCoeff (u.ofLp i) k = 0) ∧
          (∑ i : Fin d, (k i : ℝ) * torusSinCoeff (u.ofLp i) k = 0) := by rfl

/-- Characterization of `IsPeriodicDivFree`. -/
theorem isPeriodicDivFree_iff (d : ℕ) {L : ℝ} (u : PeriodicVecL2 d L) :
    IsPeriodicDivFree d u ↔
      (∀ i : Fin d, IsPeriodicZeroMean (u.ofLp i)) ∧
        ∀ k : Fin d → ℤ,
          (∑ i : Fin d, (k i : ℝ) * torusCosCoeff (u.ofLp i) k = 0) ∧
          (∑ i : Fin d, (k i : ℝ) * torusSinCoeff (u.ofLp i) k = 0) := by rfl

/-- `0` is divergence-free and zero-mean for `0 < L`. -/
theorem isPeriodicDivFree_zero {d : ℕ} {L : ℝ} (hL : 0 < L) :
    IsPeriodicDivFree d (0 : PeriodicVecL2 d L) := by
  refine ⟨fun i ↦ isPeriodicZeroMean_zero hL, fun k ↦ ?_⟩
  simp only [PiLp.zero_apply, torusCosCoeff_zero_periodic hL, torusSinCoeff_zero_periodic hL,
    mul_zero, Finset.sum_const_zero, and_self]

/-- `IsPeriodicDivFree` is closed under addition for `0 < L`. -/
theorem IsPeriodicDivFree.add {d : ℕ} {L : ℝ} (hL : 0 < L) {u v : PeriodicVecL2 d L}
    (hu : IsPeriodicDivFree d u) (hv : IsPeriodicDivFree d v) :
    IsPeriodicDivFree d (u + v) := by
  refine ⟨fun i ↦ (hu.1 i).add hL (hv.1 i), fun k ↦ ⟨?_, ?_⟩⟩
  · simp only [PiLp.add_apply, torusCosCoeff_add_periodic hL, mul_add, Finset.sum_add_distrib,
      (hu.2 k).1, (hv.2 k).1, add_zero]
  · simp only [PiLp.add_apply, torusSinCoeff_add_periodic hL, mul_add, Finset.sum_add_distrib,
      (hu.2 k).2, (hv.2 k).2, add_zero]

/-- `IsPeriodicDivFree` is closed under scalar multiplication for `0 < L`. -/
theorem IsPeriodicDivFree.smul {d : ℕ} {L : ℝ} (hL : 0 < L) (c : ℝ) {u : PeriodicVecL2 d L}
    (hu : IsPeriodicDivFree d u) : IsPeriodicDivFree d (c • u) := by
  refine ⟨fun i ↦ (hu.1 i).smul hL c, fun k ↦ ⟨?_, ?_⟩⟩
  · simp only [PiLp.smul_apply, torusCosCoeff_smul_periodic hL]
    calc ∑ i : Fin d, (k i : ℝ) * (c * torusCosCoeff (u.ofLp i) k)
        = c * ∑ i : Fin d, (k i : ℝ) * torusCosCoeff (u.ofLp i) k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 0 := by rw [(hu.2 k).1, mul_zero]
  · simp only [PiLp.smul_apply, torusSinCoeff_smul_periodic hL]
    calc ∑ i : Fin d, (k i : ℝ) * (c * torusSinCoeff (u.ofLp i) k)
        = c * ∑ i : Fin d, (k i : ℝ) * torusSinCoeff (u.ofLp i) k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 0 := by rw [(hu.2 k).2, mul_zero]

/-- Smooth compatibility: a $C^1$ periodic vector field `u` matches `IsPeriodicDivFree` iff every
component has zero integral and `smoothPeriodicDiv d L u = 0` everywhere. -/
theorem isPeriodicDivFree_iff_smoothPeriodicDiv_eq_zero {d : ℕ} {L : ℝ} (hL : 0 < L)
    (u : UnitAddTorus (Fin d) → Fin d → ℝ)
    (hu : ∀ i : Fin d, ContDiff ℝ 1 (TauCeti.UnitAddTorus.torusLift fun z ↦ u z i))
    {uLp : PeriodicVecL2 d L}
    (hrep : ∀ i : Fin d, (uLp.ofLp i : UnitAddTorus (Fin d) → ℝ) =ᵐ[periodicBoxMeasure d L]
      fun z ↦ u z i) :
    IsPeriodicDivFree d uLp ↔
      (∀ i : Fin d, ∫ z, u z i ∂(periodicBoxMeasure d L) = 0) ∧
        ∀ z : UnitAddTorus (Fin d), smoothPeriodicDiv d L u z = 0 := by
  have hcos_eq (i : Fin d) (k : Fin d → ℤ) :
      torusCosCoeff (uLp.ofLp i) k = torusCosCoeff (fun z ↦ u z i) k :=
    torusCosCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL).1 (hrep i)) k
  have hsin_eq (i : Fin d) (k : Fin d → ℤ) :
      torusSinCoeff (uLp.ofLp i) k = torusSinCoeff (fun z ↦ u z i) k :=
    torusSinCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL).1 (hrep i)) k
  have hmean_iff (i : Fin d) :
      IsPeriodicZeroMean (uLp.ofLp i) ↔ ∫ z, u z i ∂(periodicBoxMeasure d L) = 0 := by
    rw [isPeriodicZeroMean_iff, hcos_eq i 0, torusCosCoeff_def]
    simp only [neg_zero, mFourier_zero, FunLike.coe_one, Pi.one_apply, Complex.one_re,
      one_smul]
    rw [integral_periodicBoxMeasure_real hL.le]
    exact ⟨fun h ↦ by rw [h, mul_zero],
      fun h ↦ (mul_eq_zero.1 h).resolve_left (pow_pos hL d).ne'⟩
  have hdiv_cont : Continuous (smoothPeriodicDiv d L u) :=
    continuous_finsetSum Finset.univ fun i _ ↦ continuous_scaledTorusPartDeriv L (hu i) i
  have hdiv_mem : MemLp (smoothPeriodicDiv d L u) 2 (volume : Measure (UnitAddTorus (Fin d))) :=
    hdiv_cont.memLp_of_hasCompactSupport (.of_compactSpace _)
  have h2piL : (2 * Real.pi / L) ≠ 0 := div_ne_zero (by positivity) hL.ne'
  have hdiv_iff :
      (∀ k : Fin d → ℤ,
        (∑ i : Fin d, (k i : ℝ) * torusCosCoeff (uLp.ofLp i) k = 0) ∧
        (∑ i : Fin d, (k i : ℝ) * torusSinCoeff (uLp.ofLp i) k = 0)) ↔
        ∀ z : UnitAddTorus (Fin d), smoothPeriodicDiv d L u z = 0 := by
    constructor
    · intro h z
      have h0 : hdiv_mem.toLp (smoothPeriodicDiv d L u) = 0 := by
        refine eq_of_torusCoeff_eq (fun k ↦ ?_) (fun k ↦ ?_)
        · rw [torusCosCoeff_congr_ae hdiv_mem.coeFn_toLp,
            torusCosCoeff_congr_ae (Lp.coeFn_zero ℝ 2 volume),
            torusCosCoeff_smoothPeriodicDiv L hu k]
          simp_rw [← hsin_eq _ k, (h k).2, mul_zero,
            show torusCosCoeff (0 : UnitAddTorus (Fin d) → ℝ) k = 0 by simp [torusCosCoeff_def]]
        · rw [torusSinCoeff_congr_ae hdiv_mem.coeFn_toLp,
            torusSinCoeff_congr_ae (Lp.coeFn_zero ℝ 2 volume),
            torusSinCoeff_smoothPeriodicDiv L hu k]
          simp_rw [← hcos_eq _ k, (h k).1, mul_zero,
            show torusSinCoeff (0 : UnitAddTorus (Fin d) → ℝ) k = 0 by simp [torusSinCoeff_def]]
      have hae : (smoothPeriodicDiv d L u) =ᵐ[volume] 0 := by
        filter_upwards [hdiv_mem.coeFn_toLp,
          Lp.coeFn_zero ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))] with x hx1 hx2
        rw [← hx1, h0, hx2]
      exact congrFun ((Continuous.ae_eq_iff_eq volume hdiv_cont continuous_zero).1 hae) z
    · intro hz k
      have hc : torusCosCoeff (smoothPeriodicDiv d L u) k = 0 := by
        rw [torusCosCoeff_def]
        simp_rw [hz, smul_zero, integral_zero]
      have hs : torusSinCoeff (smoothPeriodicDiv d L u) k = 0 := by
        rw [torusSinCoeff_def]
        simp_rw [hz, smul_zero, integral_zero]
      rw [torusCosCoeff_smoothPeriodicDiv L hu k] at hc
      rw [torusSinCoeff_smoothPeriodicDiv L hu k] at hs
      simp_rw [hcos_eq _ k, hsin_eq _ k]
      exact ⟨(mul_eq_zero.1 hs).resolve_left h2piL,
        (mul_eq_zero.1 hc).resolve_left (neg_ne_zero.2 h2piL)⟩
  exact ⟨fun ⟨hm, hd⟩ ↦ ⟨fun i ↦ (hmean_iff i).1 (hm i), hdiv_iff.1 hd⟩,
    fun ⟨hm, hd⟩ ↦ ⟨fun i ↦ (hmean_iff i).2 (hm i), hdiv_iff.2 hd⟩⟩

/-- Smooth planar shear-wave witness: `(0, cos(2π z_0))` is $C^\infty$ periodic, has zero mean,
is everywhere divergence-free, is nonzero, and has nonzero scalar curl. -/
theorem exists_nontrivial_smooth_divFree_two {L : ℝ} (hL : 0 < L) :
    ∃ u : UnitAddTorus (Fin 2) → Fin 2 → ℝ,
      (∀ i : Fin 2, IsSmoothPeriodicTorus 2 L (fun z ↦ u z i)) ∧
      (∀ i : Fin 2, ∫ z, u z i ∂(periodicBoxMeasure 2 L) = 0) ∧
      (∀ z : UnitAddTorus (Fin 2), smoothPeriodicDiv 2 L u z = 0) ∧
      u ≠ 0 ∧ periodicCurl2D L u ≠ 0 := by
  let k0 : Fin 2 → ℤ := Pi.single 0 1
  let f : UnitAddTorus (Fin 2) → ℝ := fun z ↦ (mFourier k0 z).re
  let u : UnitAddTorus (Fin 2) → Fin 2 → ℝ := fun z i ↦ if i = 1 then f z else 0
  have hf_cd : ContDiff ℝ ∞ (TauCeti.UnitAddTorus.torusLift f) :=
    (contDiff_torusLift_mFourier_re_im k0).1
  have hu_sm (i : Fin 2) : IsSmoothPeriodicTorus 2 L (fun z ↦ u z i) := by
    rw [isSmoothPeriodicTorus_iff_contDiff_torusLift hL.ne']
    by_cases hi : i = 1
    · subst hi
      rw [show TauCeti.UnitAddTorus.torusLift (fun z ↦ u z 1) =
          TauCeti.UnitAddTorus.torusLift f from
        funext fun _ ↦ by simp [TauCeti.UnitAddTorus.torusLift_apply, u]]
      exact hf_cd
    · rw [show TauCeti.UnitAddTorus.torusLift (fun z ↦ u z i) = fun _ ↦ (0 : ℝ) from
        funext fun _ ↦ by simp [TauCeti.UnitAddTorus.torusLift_apply, u, hi]]
      exact contDiff_const
  have hmean : ∀ i : Fin 2, ∫ z, u z i ∂(periodicBoxMeasure 2 L) = 0 := fun i ↦ by
    rw [integral_periodicBoxMeasure_real hL.le]
    fin_cases i
    · simp [u]
    · have hk0_ne : k0 ≠ 0 := fun h ↦ by simpa [k0] using congrFun h 0
      have hint : Integrable (mFourier k0) (volume : Measure (UnitAddTorus (Fin 2))) :=
        (mFourier k0).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
      have hcomm := Complex.reCLM.integral_comp_comm hint
      change ∫ z, (mFourier k0 z).re = (∫ z, mFourier k0 z).re at hcomm
      simp only [u, Fin.mk_one, ↓reduceIte, f]
      rw [hcomm, TauCeti.UnitAddTorus.integral_mFourier,
        ite_eq_right_iff.mpr fun h ↦ absurd h hk0_ne, Complex.zero_re, mul_zero]
  have hdiv : ∀ z : UnitAddTorus (Fin 2), smoothPeriodicDiv 2 L u z = 0 := fun z ↦ by
    rw [smoothPeriodicDiv_apply, Fin.sum_univ_two]
    have h0 : scaledTorusPartDeriv 2 L (fun w ↦ u w 0) 0 z = 0 := by
      simp [u, scaledTorusPartDeriv_apply, TauCeti.UnitAddTorus.torusPartDeriv_apply]
    have h1 : scaledTorusPartDeriv 2 L (fun w ↦ u w 1) 1 z = 0 := by
      have hk01 : k0 1 = 0 := by simp [k0]
      simp only [u, Fin.isValue, ↓reduceIte, scaledTorusPartDeriv_apply]
      rw [(torusPartDeriv_mFourier_re_im k0 1 z).1, hk01]
      simp
    rw [h0, h1, add_zero]
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have hv := congrFun (congrFun h0 0) 1
    have hf0 : f 0 = 1 := by
      simp only [f]
      rw [show (0 : UnitAddTorus (Fin 2)) = fun _ ↦ ((0 : ℝ) : UnitAddCircle) from rfl,
        TauCeti.UnitAddTorus.mFourier_coe_apply]
      simp
    have hv' : f 0 = 0 := by simpa [u] using hv
    exact one_ne_zero (hf0.symm.trans hv')
  have hcurl_ne : periodicCurl2D L u ≠ 0 := fun h0 ↦ by
    let z1 : UnitAddTorus (Fin 2) := fun j ↦ (((1 / 4 : ℝ) : UnitAddCircle))
    have hz := congrFun h0 z1
    rw [periodicCurl2D_apply] at hz
    have h1 : scaledTorusPartDeriv 2 L (fun w ↦ u w 0) 1 z1 = 0 := by
      simp [u, scaledTorusPartDeriv_apply, TauCeti.UnitAddTorus.torusPartDeriv_apply]
    have h0' : scaledTorusPartDeriv 2 L (fun w ↦ u w 1) 0 z1 =
        L⁻¹ * (-(2 * Real.pi) * (mFourier k0 z1).im) := by
      simp only [u, Fin.isValue, ↓reduceIte, scaledTorusPartDeriv_apply]
      rw [(torusPartDeriv_mFourier_re_im k0 0 z1).1]
      simp [k0]
    have him : (mFourier k0 z1).im = 1 := by
      change (mFourier k0 (fun j ↦ (((1 / 4 : ℝ) : UnitAddCircle)))).im = 1
      rw [TauCeti.UnitAddTorus.mFourier_coe_apply]
      have hs : (∑ j : Fin 2, (k0 j : ℂ) * ((1 / 4 : ℝ) : ℂ)) = (1 / 4 : ℝ) := by
        rw [Fin.sum_univ_two]; simp [k0]
      rw [hs, show 2 * ↑Real.pi * I * ((1 / 4 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * I by
        push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp [Real.sin_pi_div_two]
    rw [h1, sub_zero, h0', him, Pi.zero_apply] at hz
    have hlt : L⁻¹ * (-(2 * Real.pi) * 1) < 0 :=
      mul_neg_of_pos_of_neg (inv_pos.2 hL) (by linarith [Real.pi_pos])
    exact hlt.ne hz
  exact ⟨u, hu_sm, hmean, hdiv, hu_ne, hcurl_ne⟩

private def lpCosCoeffCLM (d : ℕ) (L : ℝ) [hL : Fact (0 < L)] (k : Fin d → ℤ) :
    Lp ℝ 2 (periodicBoxMeasure d L) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ torusCosCoeff f k
      map_add' := fun f g ↦ torusCosCoeff_add_periodic hL.out f g k
      map_smul' := fun c f ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, torusCosCoeff_smul_periodic hL.out] }
    (Real.sqrt (L ^ d))⁻¹ fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hLd : 0 < L ^ d := pow_pos hL.out d
      have hsq : L ^ d * torusCosCoeff f k ^ 2 ≤ ‖f‖ ^ 2 := by
        have hts := hasSum_norm_sq_periodicBoxMeasure hL.out f
        have h1 := hts.summable.le_tsum k fun j _ ↦ mul_nonneg hLd.le (by positivity)
        rw [hts.tsum_eq] at h1
        exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hLd.le).trans h1
      have hmul : Real.sqrt (L ^ d) * |torusCosCoeff f k| ≤ ‖f‖ := by
        have h2 : (Real.sqrt (L ^ d) * |torusCosCoeff f k|) ^ 2 ≤ ‖f‖ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hLd.le, sq_abs]; exact hsq
        nlinarith [norm_nonneg f,
          mul_nonneg (Real.sqrt_nonneg (L ^ d)) (abs_nonneg (torusCosCoeff f k))]
      rw [Real.norm_eq_abs]
      exact (le_inv_mul_iff₀ (Real.sqrt_pos.2 hLd)).2 hmul

private theorem lpCosCoeffCLM_apply (d : ℕ) (L : ℝ) [Fact (0 < L)] (k : Fin d → ℤ)
    (f : Lp ℝ 2 (periodicBoxMeasure d L)) :
    lpCosCoeffCLM d L k f = torusCosCoeff f k :=
  rfl

private def lpSinCoeffCLM (d : ℕ) (L : ℝ) [hL : Fact (0 < L)] (k : Fin d → ℤ) :
    Lp ℝ 2 (periodicBoxMeasure d L) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ torusSinCoeff f k
      map_add' := fun f g ↦ torusSinCoeff_add_periodic hL.out f g k
      map_smul' := fun c f ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, torusSinCoeff_smul_periodic hL.out] }
    (Real.sqrt (L ^ d))⁻¹ fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hLd : 0 < L ^ d := pow_pos hL.out d
      have hsq : L ^ d * torusSinCoeff f k ^ 2 ≤ ‖f‖ ^ 2 := by
        have hts := hasSum_norm_sq_periodicBoxMeasure hL.out f
        have h1 := hts.summable.le_tsum k fun j _ ↦ mul_nonneg hLd.le (by positivity)
        rw [hts.tsum_eq] at h1
        exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) hLd.le).trans h1
      have hmul : Real.sqrt (L ^ d) * |torusSinCoeff f k| ≤ ‖f‖ := by
        have h2 : (Real.sqrt (L ^ d) * |torusSinCoeff f k|) ^ 2 ≤ ‖f‖ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hLd.le, sq_abs]; exact hsq
        nlinarith [norm_nonneg f,
          mul_nonneg (Real.sqrt_nonneg (L ^ d)) (abs_nonneg (torusSinCoeff f k))]
      rw [Real.norm_eq_abs]
      exact (le_inv_mul_iff₀ (Real.sqrt_pos.2 hLd)).2 hmul

private theorem lpSinCoeffCLM_apply (d : ℕ) (L : ℝ) [Fact (0 < L)] (k : Fin d → ℤ)
    (f : Lp ℝ 2 (periodicBoxMeasure d L)) :
    lpSinCoeffCLM d L k f = torusSinCoeff f k :=
  rfl

/-- Closed linear subspace of zero-mean, divergence-free vector fields in `PeriodicVecL2 d L`. -/
def periodicSolenoidalL2Submodule (d : ℕ) (L : ℝ) [hL : Fact (0 < L)] :
    Submodule ℝ (PeriodicVecL2 d L) where
  carrier := {u | IsPeriodicDivFree d u}
  zero_mem' := isPeriodicDivFree_zero hL.out
  add_mem' hu hv := hu.add hL.out hv
  smul_mem' c _ hu := hu.smul hL.out c

/-- Membership characterization for `periodicSolenoidalL2Submodule`. -/
@[simp, grind =]
theorem mem_periodicSolenoidalL2Submodule_iff {d : ℕ} {L : ℝ} [Fact (0 < L)]
    (u : PeriodicVecL2 d L) :
    u ∈ periodicSolenoidalL2Submodule d L ↔ IsPeriodicDivFree d u := by rfl

/-- `periodicSolenoidalL2Submodule d L` is closed in `PeriodicVecL2 d L`. -/
theorem isClosed_periodicSolenoidalL2Submodule (d : ℕ) (L : ℝ) [Fact (0 < L)] :
    IsClosed (periodicSolenoidalL2Submodule d L : Set (PeriodicVecL2 d L)) := by
  let proj : Fin d → PeriodicVecL2 d L →L[ℝ] Lp ℝ 2 (periodicBoxMeasure d L) := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) i).comp
      (PiLp.continuousLinearEquiv 2 ℝ _).toContinuousLinearMap
  let meanFn : Fin d → PeriodicVecL2 d L → ℝ := fun i u ↦ lpCosCoeffCLM d L 0 (proj i u)
  let divCosFn : (Fin d → ℤ) → PeriodicVecL2 d L → ℝ :=
    fun k u ↦ ∑ i : Fin d, (k i : ℝ) * lpCosCoeffCLM d L k (proj i u)
  let divSinFn : (Fin d → ℤ) → PeriodicVecL2 d L → ℝ :=
    fun k u ↦ ∑ i : Fin d, (k i : ℝ) * lpSinCoeffCLM d L k (proj i u)
  have hmean_cont (i : Fin d) : Continuous (meanFn i) :=
    (lpCosCoeffCLM d L 0).continuous.comp (proj i).continuous
  have hcos_cont (k : Fin d → ℤ) : Continuous (divCosFn k) :=
    continuous_finsetSum _ fun i _ ↦
      continuous_const.mul ((lpCosCoeffCLM d L k).continuous.comp (proj i).continuous)
  have hsin_cont (k : Fin d → ℤ) : Continuous (divSinFn k) :=
    continuous_finsetSum _ fun i _ ↦
      continuous_const.mul ((lpSinCoeffCLM d L k).continuous.comp (proj i).continuous)
  have hset : (periodicSolenoidalL2Submodule d L : Set (PeriodicVecL2 d L)) =
      (⋂ i : Fin d, meanFn i ⁻¹' {0}) ∩
      (⋂ k : Fin d → ℤ, divCosFn k ⁻¹' {0}) ∩
      (⋂ k : Fin d → ℤ, divSinFn k ⁻¹' {0}) := by
    ext u
    simp only [SetLike.mem_coe, mem_periodicSolenoidalL2Submodule_iff, isPeriodicDivFree_iff,
      Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff, meanFn,
      divCosFn, divSinFn, lpCosCoeffCLM_apply, lpSinCoeffCLM_apply, proj,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      PiLp.continuousLinearEquiv_apply, ContinuousLinearMap.proj_apply]
    simp only [isPeriodicZeroMean_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, fun k ↦ (h2 k).1⟩, fun k ↦ (h2 k).2⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, fun k ↦ ⟨h2 k, h3 k⟩⟩⟩
  rw [hset]
  exact ((isClosed_iInter fun i ↦ isClosed_singleton.preimage (hmean_cont i)).inter
    (isClosed_iInter fun k ↦ isClosed_singleton.preimage (hcos_cont k))).inter
    (isClosed_iInter fun k ↦ isClosed_singleton.preimage (hsin_cont k))

/-- Solenoidal $L^2$ Hilbert space $H = \{u \in L^2([0, L]^d; \mathbb{R}^d) : \int u = 0,\,
\mathrm{div}\,u = 0\}$. -/
abbrev PeriodicSolenoidalL2 (d : ℕ) (L : ℝ) [Fact (0 < L)] : Type :=
  ↥(periodicSolenoidalL2Submodule d L)

/-- Completeness of `PeriodicSolenoidalL2 d L`. -/
instance instCompleteSpacePeriodicSolenoidalL2 (d : ℕ) (L : ℝ) [Fact (0 < L)] :
    CompleteSpace (PeriodicSolenoidalL2 d L) :=
  (isClosed_periodicSolenoidalL2Submodule d L).completeSpace_coe

/-- Component extraction on `PeriodicSolenoidalL2 d L`. -/
def PeriodicSolenoidalL2.comp {d : ℕ} {L : ℝ} [Fact (0 < L)] (u : PeriodicSolenoidalL2 d L)
    (i : Fin d) : Lp ℝ 2 (periodicBoxMeasure d L) :=
  u.val.ofLp i

/-- Definitional unfolding of `PeriodicSolenoidalL2.comp`. -/
theorem PeriodicSolenoidalL2.comp_def {d : ℕ} {L : ℝ} [Fact (0 < L)]
    (u : PeriodicSolenoidalL2 d L) (i : Fin d) :
    PeriodicSolenoidalL2.comp u i = u.val.ofLp i := by rfl

@[simp, grind =]
theorem PeriodicSolenoidalL2.comp_zero {d : ℕ} {L : ℝ} [Fact (0 < L)] (i : Fin d) :
    (0 : PeriodicSolenoidalL2 d L).comp i = 0 := by rfl

@[simp, grind =]
theorem PeriodicSolenoidalL2.comp_add {d : ℕ} {L : ℝ} [Fact (0 < L)]
    (u v : PeriodicSolenoidalL2 d L) (i : Fin d) :
    (u + v).comp i = u.comp i + v.comp i := by rfl

@[simp, grind =]
theorem PeriodicSolenoidalL2.comp_neg {d : ℕ} {L : ℝ} [Fact (0 < L)]
    (u : PeriodicSolenoidalL2 d L) (i : Fin d) :
    (-u).comp i = -u.comp i := by rfl

@[simp, grind =]
theorem PeriodicSolenoidalL2.comp_sub {d : ℕ} {L : ℝ} [Fact (0 < L)]
    (u v : PeriodicSolenoidalL2 d L) (i : Fin d) :
    (u - v).comp i = u.comp i - v.comp i := by rfl

@[simp, grind =]
theorem PeriodicSolenoidalL2.comp_smul {d : ℕ} {L : ℝ} [Fact (0 < L)] (c : ℝ)
    (u : PeriodicSolenoidalL2 d L) (i : Fin d) :
    (c • u).comp i = c • u.comp i := by rfl

/-- Componentwise extensionality for `PeriodicSolenoidalL2 d L`. -/
theorem PeriodicSolenoidalL2.ext_comp {d : ℕ} {L : ℝ} [Fact (0 < L)]
    {u v : PeriodicSolenoidalL2 d L} (h : ∀ i : Fin d, u.comp i = v.comp i) : u = v :=
  Subtype.ext (WithLp.ofLp_injective 2 (funext h))

/-- Inner product formula on `PeriodicSolenoidalL2 d L`. -/
theorem PeriodicSolenoidalL2.inner_eq {d : ℕ} {L : ℝ} [Fact (0 < L)]
    (u v : PeriodicSolenoidalL2 d L) :
    ⟪u, v⟫_ℝ = ∑ i : Fin d, ⟪u.comp i, v.comp i⟫_ℝ :=
  PiLp.inner_apply u.val v.val

/-- Squared-norm formula on `PeriodicSolenoidalL2 d L`. -/
theorem PeriodicSolenoidalL2.norm_sq_eq {d : ℕ} {L : ℝ} [Fact (0 < L)]
    (u : PeriodicSolenoidalL2 d L) :
    ‖u‖ ^ 2 = ∑ i : Fin d, ‖u.comp i‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 _ u.val

/-- Closed linear subspace of solenoidal vector fields in `PeriodicVecSobolev d L s`. -/
def periodicSolenoidalSobolevSubmodule (d : ℕ) (L : ℝ) [Fact (0 < L)] (s : ℕ) :
    Submodule ℝ (PeriodicVecSobolev d L s) :=
  (periodicSolenoidalL2Submodule d L).comap
    (periodicVecSobolevToL2 (d := d) (L := L) (s := s)).toLinearMap

/-- Membership characterization for `periodicSolenoidalSobolevSubmodule`. -/
@[simp, grind =]
theorem mem_periodicSolenoidalSobolevSubmodule_iff {d : ℕ} {L : ℝ} [Fact (0 < L)] {s : ℕ}
    (u : PeriodicVecSobolev d L s) :
    u ∈ periodicSolenoidalSobolevSubmodule d L s ↔
      IsPeriodicDivFree d (periodicVecSobolevToL2 u) := by
  simp [periodicSolenoidalSobolevSubmodule]

/-- `periodicSolenoidalSobolevSubmodule d L s` is closed in `PeriodicVecSobolev d L s`. -/
theorem isClosed_periodicSolenoidalSobolevSubmodule (d : ℕ) (L : ℝ) [Fact (0 < L)] (s : ℕ) :
    IsClosed (periodicSolenoidalSobolevSubmodule d L s : Set (PeriodicVecSobolev d L s)) :=
  (isClosed_periodicSolenoidalL2Submodule d L).preimage
    (periodicVecSobolevToL2 (d := d) (L := L) (s := s)).continuous

/-- Solenoidal Sobolev Hilbert space $V_s = H^s_{\mathrm{per}}([0, L]^d; \mathbb{R}^d) \cap H$
endowed with the full $H^s$ Hilbert inner product. -/
abbrev PeriodicSolenoidalSobolev (d : ℕ) (L : ℝ) [Fact (0 < L)] (s : ℕ) : Type :=
  ↥(periodicSolenoidalSobolevSubmodule d L s)

/-- Completeness of `PeriodicSolenoidalSobolev d L s`. -/
instance instCompleteSpacePeriodicSolenoidalSobolev (d : ℕ) (L : ℝ) [Fact (0 < L)] (s : ℕ) :
    CompleteSpace (PeriodicSolenoidalSobolev d L s) :=
  (isClosed_periodicSolenoidalSobolevSubmodule d L s).completeSpace_coe

/-- Component extraction on `PeriodicSolenoidalSobolev d L s`. -/
def PeriodicSolenoidalSobolev.comp {d : ℕ} {L : ℝ} [Fact (0 < L)] {s : ℕ}
    (u : PeriodicSolenoidalSobolev d L s) (i : Fin d) : PeriodicSobolev d L s :=
  u.val.ofLp i

/-- Definitional unfolding of `PeriodicSolenoidalSobolev.comp`. -/
theorem PeriodicSolenoidalSobolev.comp_def {d : ℕ} {L : ℝ} [Fact (0 < L)] {s : ℕ}
    (u : PeriodicSolenoidalSobolev d L s) (i : Fin d) :
    PeriodicSolenoidalSobolev.comp u i = u.val.ofLp i := by rfl

@[simp, grind =]
theorem PeriodicSolenoidalSobolev.comp_zero {d : ℕ} {L : ℝ} [Fact (0 < L)] {s : ℕ} (i : Fin d) :
    (0 : PeriodicSolenoidalSobolev d L s).comp i = 0 := by rfl

@[simp, grind =]
theorem PeriodicSolenoidalSobolev.comp_add {d : ℕ} {L : ℝ} [Fact (0 < L)] {s : ℕ}
    (u v : PeriodicSolenoidalSobolev d L s) (i : Fin d) :
    (u + v).comp i = u.comp i + v.comp i := by rfl

@[simp, grind =]
theorem PeriodicSolenoidalSobolev.comp_smul {d : ℕ} {L : ℝ} [Fact (0 < L)] {s : ℕ} (c : ℝ)
    (u : PeriodicSolenoidalSobolev d L s) (i : Fin d) :
    (c • u).comp i = c • u.comp i := by rfl

/-- Canonical continuous inclusion
`PeriodicSolenoidalSobolev d L s →L[ℝ] PeriodicSolenoidalL2 d L`. -/
def PeriodicSolenoidalSobolev.toL2 {d : ℕ} {L : ℝ} [Fact (0 < L)] {s : ℕ} :
    PeriodicSolenoidalSobolev d L s →L[ℝ] PeriodicSolenoidalL2 d L :=
  (periodicVecSobolevToL2.comp (periodicSolenoidalSobolevSubmodule d L s).subtypeL).codRestrict
    (periodicSolenoidalL2Submodule d L)
    fun u ↦ (mem_periodicSolenoidalSobolevSubmodule_iff _).1 u.property

@[simp, grind =]
theorem PeriodicSolenoidalSobolev.toL2_comp {d : ℕ} {L : ℝ} [Fact (0 < L)] {s : ℕ}
    (u : PeriodicSolenoidalSobolev d L s) (i : Fin d) :
    (u.toL2).comp i = PeriodicSobolev.toL2 (u.comp i) := by rfl

/-- Homogeneous solenoidal Sobolev Hilbert space
$V = \{u \in H^1_{\mathrm{per}}([0, L]^d; \mathbb{R}^d) : \int u = 0,\, \mathrm{div}\,u = 0\}$,
equipped directly with the Dirichlet gradient inner product
`⟪u, v⟫_V = ∑ i, periodicGradInner d L (u_i) (v_i)` and norm `‖u‖_V = (∑ i, ∫ |∇ u_i|²)^{1/2}`.
-/
@[ext]
structure PeriodicSolenoidalH1 (d : ℕ) (L : ℝ) [Fact (0 < L)] where
  /-- Underlying vector $H^1$ function. -/
  val : PeriodicVecSobolev d L 1
  /-- Zero-mean and divergence-free constraint. -/
  mem : IsPeriodicDivFree d (periodicVecSobolevToL2 val)

namespace PeriodicSolenoidalH1

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]

/-- Injectivity of `PeriodicSolenoidalH1.val`. -/
theorem val_injective :
    Function.Injective
      (PeriodicSolenoidalH1.val : PeriodicSolenoidalH1 d L → PeriodicVecSobolev d L 1) :=
  fun _ _ h ↦ PeriodicSolenoidalH1.ext h

/-- Component extraction on `PeriodicSolenoidalH1 d L`. -/
def comp (u : PeriodicSolenoidalH1 d L) (i : Fin d) : PeriodicSobolev d L 1 := u.val.ofLp i

/-- Definitional unfolding of `PeriodicSolenoidalH1.comp`. -/
theorem comp_def (u : PeriodicSolenoidalH1 d L) (i : Fin d) :
    u.comp i = u.val.ofLp i := by rfl

instance instZero : Zero (PeriodicSolenoidalH1 d L) :=
  ⟨⟨0, by simpa only [map_zero] using isPeriodicDivFree_zero hL.out⟩⟩

instance instAdd : Add (PeriodicSolenoidalH1 d L) :=
  ⟨fun u v ↦ ⟨u.val + v.val, by simpa only [map_add] using u.mem.add hL.out v.mem⟩⟩

instance instNeg : Neg (PeriodicSolenoidalH1 d L) :=
  ⟨fun u ↦ ⟨-u.val, by
    have hs := u.mem.smul hL.out (-1)
    simpa only [map_neg, neg_one_smul] using hs⟩⟩

instance instSub : Sub (PeriodicSolenoidalH1 d L) :=
  ⟨fun u v ↦ ⟨u.val - v.val, by
    rw [sub_eq_add_neg, map_add, map_neg]
    exact u.mem.add hL.out (by simpa only [neg_one_smul] using v.mem.smul hL.out (-1))⟩⟩

instance instSMulReal : SMul ℝ (PeriodicSolenoidalH1 d L) :=
  ⟨fun c u ↦ ⟨c • u.val, by simpa only [map_smul] using u.mem.smul hL.out c⟩⟩

instance instSMulNat : SMul ℕ (PeriodicSolenoidalH1 d L) := ⟨fun n u ↦ (n : ℝ) • u⟩

instance instSMulInt : SMul ℤ (PeriodicSolenoidalH1 d L) := ⟨fun n u ↦ (n : ℝ) • u⟩

@[simp] theorem val_zero : (0 : PeriodicSolenoidalH1 d L).val = 0 := by rfl

@[simp] theorem val_add (u v : PeriodicSolenoidalH1 d L) : (u + v).val = u.val + v.val := by rfl

@[simp] theorem val_neg (u : PeriodicSolenoidalH1 d L) : (-u).val = -u.val := by rfl

@[simp] theorem val_sub (u v : PeriodicSolenoidalH1 d L) : (u - v).val = u.val - v.val := by rfl

@[simp] theorem val_smul (c : ℝ) (u : PeriodicSolenoidalH1 d L) : (c • u).val = c • u.val := by
  rfl

@[simp, grind =] theorem comp_zero (i : Fin d) :
    (0 : PeriodicSolenoidalH1 d L).comp i = 0 := by rfl

@[simp, grind =] theorem comp_add (u v : PeriodicSolenoidalH1 d L) (i : Fin d) :
    (u + v).comp i = u.comp i + v.comp i := by rfl

@[simp, grind =] theorem comp_neg (u : PeriodicSolenoidalH1 d L) (i : Fin d) :
    (-u).comp i = -u.comp i := by rfl

@[simp, grind =] theorem comp_sub (u v : PeriodicSolenoidalH1 d L) (i : Fin d) :
    (u - v).comp i = u.comp i - v.comp i := by rfl

@[simp, grind =] theorem comp_smul (c : ℝ) (u : PeriodicSolenoidalH1 d L) (i : Fin d) :
    (c • u).comp i = c • u.comp i := by rfl

/-- Componentwise extensionality for `PeriodicSolenoidalH1 d L`. -/
theorem ext_comp {u v : PeriodicSolenoidalH1 d L} (h : ∀ i : Fin d, u.comp i = v.comp i) :
    u = v :=
  PeriodicSolenoidalH1.ext (WithLp.ofLp_injective 2 (funext h))

instance instAddCommGroup : AddCommGroup (PeriodicSolenoidalH1 d L) :=
  val_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun u n ↦ by change (n : ℝ) • u.val = n • u.val; exact Nat.cast_smul_eq_nsmul ℝ n u.val)
    (fun u n ↦ by change (n : ℝ) • u.val = n • u.val; exact Int.cast_smul_eq_zsmul ℝ n u.val)

instance instModuleReal : Module ℝ (PeriodicSolenoidalH1 d L) :=
  val_injective.module ℝ ⟨⟨val, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

private theorem memℓp_gradCoeffs (u : PeriodicSobolev d L 1) :
    Memℓp (fun k : Fin d → ℤ ↦
      (WithLp.toLp 2 (Real.sqrt (L ^ d * periodicFreqSq L k) * torusCosCoeff u.val k,
        Real.sqrt (L ^ d * periodicFreqSq L k) * torusSinCoeff u.val k) :
        WithLp 2 (ℝ × ℝ))) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  refine (hasSum_periodicGradEnergy u).summable.congr fun k ↦ ?_
  have hnn : 0 ≤ L ^ d * periodicFreqSq L k :=
    mul_nonneg (pow_nonneg hL.out.le d) (periodicFreqSq_nonneg L k)
  have hsq : ‖(WithLp.toLp 2 (Real.sqrt (L ^ d * periodicFreqSq L k) * torusCosCoeff u.val k,
      Real.sqrt (L ^ d * periodicFreqSq L k) * torusSinCoeff u.val k) : WithLp 2 (ℝ × ℝ))‖ ^ 2 =
      L ^ d * periodicFreqSq L k * (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs, mul_pow,
      Real.sq_sqrt hnn]
    ring
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hsq.symm

/-- Linear isometric embedding of `PeriodicSolenoidalH1 d L` into gradient Fourier sequences. -/
def toGradSeq :
    PeriodicSolenoidalH1 d L →ₗ[ℝ]
      PiLp 2 (fun _ : Fin d ↦ lp (fun _ : Fin d → ℤ ↦ WithLp 2 (ℝ × ℝ)) 2) where
  toFun u := WithLp.toLp 2 fun i ↦
    ⟨fun k ↦ WithLp.toLp 2
        (Real.sqrt (L ^ d * periodicFreqSq L k) * torusCosCoeff (u.comp i).val k,
          Real.sqrt (L ^ d * periodicFreqSq L k) * torusSinCoeff (u.comp i).val k),
      memℓp_gradCoeffs (u.comp i)⟩
  map_add' u v := by
    ext i k
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · change Real.sqrt (L ^ d * periodicFreqSq L k) * torusCosCoeff ((u + v).comp i).val k =
        Real.sqrt (L ^ d * periodicFreqSq L k) * torusCosCoeff (u.comp i).val k +
          Real.sqrt (L ^ d * periodicFreqSq L k) * torusCosCoeff (v.comp i).val k
      rw [comp_add, PeriodicSobolev.val_add, torusCosCoeff_add_periodic hL.out, mul_add]
    · change Real.sqrt (L ^ d * periodicFreqSq L k) * torusSinCoeff ((u + v).comp i).val k =
        Real.sqrt (L ^ d * periodicFreqSq L k) * torusSinCoeff (u.comp i).val k +
          Real.sqrt (L ^ d * periodicFreqSq L k) * torusSinCoeff (v.comp i).val k
      rw [comp_add, PeriodicSobolev.val_add, torusSinCoeff_add_periodic hL.out, mul_add]
  map_smul' c u := by
    ext i k
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · change Real.sqrt (L ^ d * periodicFreqSq L k) * torusCosCoeff ((c • u).comp i).val k =
        c * (Real.sqrt (L ^ d * periodicFreqSq L k) * torusCosCoeff (u.comp i).val k)
      rw [comp_smul, PeriodicSobolev.val_smul, torusCosCoeff_smul_periodic hL.out]
      ring
    · change Real.sqrt (L ^ d * periodicFreqSq L k) * torusSinCoeff ((c • u).comp i).val k =
        c * (Real.sqrt (L ^ d * periodicFreqSq L k) * torusSinCoeff (u.comp i).val k)
      rw [comp_smul, PeriodicSobolev.val_smul, torusSinCoeff_smul_periodic hL.out]
      ring

private theorem toGradSeq_apply_ofLp_apply (u : PeriodicSolenoidalH1 d L) (i : Fin d)
    (k : Fin d → ℤ) :
    (toGradSeq u).ofLp i k =
      WithLp.toLp 2
        (Real.sqrt (L ^ d * periodicFreqSq L k) * torusCosCoeff (u.comp i).val k,
          Real.sqrt (L ^ d * periodicFreqSq L k) * torusSinCoeff (u.comp i).val k) :=
  rfl

/-- Injectivity of `toGradSeq`. -/
theorem toGradSeq_injective : Function.Injective (toGradSeq (d := d) (L := L)) := by
  intro u v huv
  refine ext_comp fun i ↦ PeriodicSobolev.ext <| eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_)
      (fun k ↦ ?_)
  · by_cases hk : k = 0
    · subst hk
      have hu0 := (u.mem.1 i)
      have hv0 := (v.mem.1 i)
      rw [periodicVecSobolevToL2_apply, PeriodicSobolev.toL2_apply, isPeriodicZeroMean_iff]
        at hu0 hv0
      exact hu0.trans hv0.symm
    · have hw : 0 < Real.sqrt (L ^ d * periodicFreqSq L k) := Real.sqrt_pos.2
        (mul_pos (pow_pos hL.out d) (periodicFreqSq_pos_of_ne_zero hL.out.ne' hk))
      have heq := congrArg (fun x : PiLp 2
          (fun _ : Fin d ↦ lp (fun _ : Fin d → ℤ ↦ WithLp 2 (ℝ × ℝ)) 2) ↦
          (WithLp.ofLp ((x.ofLp i) k)).1) huv
      exact mul_left_cancel₀ hw.ne' heq
  · by_cases hk : k = 0
    · subst hk; simp [torusSinCoeff_zero]
    · have hw : 0 < Real.sqrt (L ^ d * periodicFreqSq L k) := Real.sqrt_pos.2
        (mul_pos (pow_pos hL.out d) (periodicFreqSq_pos_of_ne_zero hL.out.ne' hk))
      have heq := congrArg (fun x : PiLp 2
          (fun _ : Fin d ↦ lp (fun _ : Fin d → ℤ ↦ WithLp 2 (ℝ × ℝ)) 2) ↦
          (WithLp.ofLp ((x.ofLp i) k)).2) huv
      exact mul_left_cancel₀ hw.ne' heq

instance instNormedAddCommGroup : NormedAddCommGroup (PeriodicSolenoidalH1 d L) :=
  fast_instance% NormedAddCommGroup.induced _ _ toGradSeq toGradSeq_injective

instance instNormedSpace : NormedSpace ℝ (PeriodicSolenoidalH1 d L) :=
  fast_instance% NormedSpace.induced ℝ _ _ toGradSeq

instance instInnerProductSpace : InnerProductSpace ℝ (PeriodicSolenoidalH1 d L) :=
  fast_instance% InnerProductSpace.induced (toGradSeq (d := d) (L := L))

/-- The inner product on `PeriodicSolenoidalH1 d L` equals
`periodicVecGradInner d L u.val v.val`. -/
theorem inner_eq_periodicVecGradInner (u v : PeriodicSolenoidalH1 d L) :
    ⟪u, v⟫_ℝ = periodicVecGradInner d L u.val v.val := by
  change ⟪toGradSeq u, toGradSeq v⟫_ℝ = _
  rw [PiLp.inner_apply, periodicVecGradInner_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 := lp.hasSum_inner (𝕜 := ℝ) ((toGradSeq u).ofLp i) ((toGradSeq v).ofLp i)
  have h2 := hasSum_periodicGradInner (u.comp i) (v.comp i)
  refine h1.unique (h2.congr_fun fun k ↦ ?_)
  symm
  rw [toGradSeq_apply_ofLp_apply, toGradSeq_apply_ofLp_apply, WithLp.prod_inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  have hsq : Real.sqrt (L ^ d * periodicFreqSq L k) *
      Real.sqrt (L ^ d * periodicFreqSq L k) = L ^ d * periodicFreqSq L k :=
    Real.mul_self_sqrt (mul_nonneg (pow_nonneg hL.out.le d) (periodicFreqSq_nonneg L k))
  calc
    L ^ d * periodicFreqSq L k *
        (torusCosCoeff (u.comp i).val k * torusCosCoeff (v.comp i).val k +
          torusSinCoeff (u.comp i).val k * torusSinCoeff (v.comp i).val k)
      = Real.sqrt (L ^ d * periodicFreqSq L k) * Real.sqrt (L ^ d * periodicFreqSq L k) *
          (torusCosCoeff (u.comp i).val k * torusCosCoeff (v.comp i).val k +
            torusSinCoeff (u.comp i).val k * torusSinCoeff (v.comp i).val k) := by rw [hsq]
    _ = _ := by ring

/-- The squared norm on `PeriodicSolenoidalH1 d L` equals `periodicVecGradEnergy d L u.val`. -/
theorem norm_sq_eq_periodicVecGradEnergy (u : PeriodicSolenoidalH1 d L) :
    ‖u‖ ^ 2 = periodicVecGradEnergy d L u.val := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_periodicVecGradInner, periodicVecGradEnergy_eq_inner]

/-- Vector periodic Poincaré inequality: `(2π / L)² ‖u‖_H² ≤ ‖u‖_V²` for all
`u : PeriodicSolenoidalH1 d L`. -/
theorem poincare_le (u : PeriodicSolenoidalH1 d L) :
    (2 * Real.pi / L) ^ 2 * ‖periodicVecSobolevToL2 u.val‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, norm_sq_eq_periodicVecGradEnergy, periodicVecGradEnergy_def,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hui := u.mem.1 i
  rw [periodicVecSobolevToL2_apply] at hui ⊢
  exact periodicPoincare_le hui

/-- Canonical continuous injection
`V →L[ℝ] H` (`PeriodicSolenoidalH1 d L →L[ℝ] PeriodicSolenoidalL2 d L`). -/
def toL2 : PeriodicSolenoidalH1 d L →L[ℝ] PeriodicSolenoidalL2 d L :=
  LinearMap.mkContinuous
    ({ toFun := fun (u : PeriodicSolenoidalH1 d L) ↦
          (⟨periodicVecSobolevToL2 u.val, u.mem⟩ : PeriodicSolenoidalL2 d L)
       map_add' := fun u v ↦ Subtype.ext (by simp)
       map_smul' := fun c u ↦ Subtype.ext (by simp) } :
      PeriodicSolenoidalH1 d L →ₗ[ℝ] PeriodicSolenoidalL2 d L)
    (L / (2 * Real.pi)) fun u ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hpoin := poincare_le u
      have hL2pi : 0 < L / (2 * Real.pi) := div_pos hL.out (by positivity)
      have hsq : ‖(⟨periodicVecSobolevToL2 u.val, u.mem⟩ : PeriodicSolenoidalL2 d L)‖ ^ 2 ≤
          (L / (2 * Real.pi) * ‖u‖) ^ 2 := by
        change ‖periodicVecSobolevToL2 u.val‖ ^ 2 ≤ _
        have hmul := mul_le_mul_of_nonneg_left hpoin (sq_nonneg (L / (2 * Real.pi)))
        refine le_of_eq_of_le ?_ (hmul.trans_eq ?_)
        · rw [← mul_assoc, ← mul_pow, show (L / (2 * Real.pi)) * (2 * Real.pi / L) = 1 by
            field_simp [hL.out.ne', Real.pi_ne_zero], one_pow, one_mul]
        · ring
      nlinarith [norm_nonneg (⟨periodicVecSobolevToL2 u.val, u.mem⟩ : PeriodicSolenoidalL2 d L),
        mul_nonneg hL2pi.le (norm_nonneg u)]

/-- Underlying `PeriodicVecL2` value of `PeriodicSolenoidalH1.toL2`. -/
@[simp]
theorem coe_toL2 (u : PeriodicSolenoidalH1 d L) : (u.toL2 : PeriodicVecL2 d L) =
    periodicVecSobolevToL2 u.val := by rfl

/-- Component evaluation of `PeriodicSolenoidalH1.toL2`. -/
@[simp, grind =]
theorem toL2_comp (u : PeriodicSolenoidalH1 d L) (i : Fin d) :
    u.toL2.comp i = PeriodicSobolev.toL2 (u.comp i) := by
  rw [PeriodicSolenoidalL2.comp_def, coe_toL2, periodicVecSobolevToL2_apply, comp_def]

/-- `PeriodicSolenoidalH1.toL2` is injective. -/
theorem toL2_injective : Function.Injective (toL2 (d := d) (L := L)) := by
  intro u v huv
  exact ext_comp fun i ↦ PeriodicSobolev.toL2_injective (by
    have := congrArg (fun w : PeriodicSolenoidalL2 d L ↦ w.comp i) huv
    simpa only [toL2_comp] using this)

/-- Squared Poincaré inequality in `H` and `V`: `‖u.toL2‖² ≤ (L / (2π))² ‖u‖²`. -/
theorem norm_toL2_sq_le (u : PeriodicSolenoidalH1 d L) :
    ‖u.toL2‖ ^ 2 ≤ (L / (2 * Real.pi)) ^ 2 * ‖u‖ ^ 2 := by
  have hpoin : (2 * Real.pi / L) ^ 2 * ‖u.toL2‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    change (2 * Real.pi / L) ^ 2 * ‖(u.toL2 : PeriodicVecL2 d L)‖ ^ 2 ≤ ‖u‖ ^ 2
    rw [coe_toL2]
    exact poincare_le u
  have hmul := mul_le_mul_of_nonneg_left hpoin (sq_nonneg (L / (2 * Real.pi)))
  refine le_of_eq_of_le ?_ hmul
  rw [← mul_assoc, ← mul_pow, show (L / (2 * Real.pi)) * (2 * Real.pi / L) = 1 by
    field_simp [hL.out.ne', Real.pi_ne_zero], one_pow, one_mul]

/-- Poincaré inequality in `H` and `V`: `‖u.toL2‖ ≤ (L / (2π)) * ‖u‖`. -/
theorem norm_toL2_le (u : PeriodicSolenoidalH1 d L) :
    ‖u.toL2‖ ≤ (L / (2 * Real.pi)) * ‖u‖ :=
  toL2.le_of_opNorm_le (ContinuousLinearMap.opNorm_le_bound _
    (div_nonneg hL.out.le (by positivity)) fun v ↦ by
      have hsq : ‖v.toL2‖ ^ 2 ≤ (L / (2 * Real.pi) * ‖v‖) ^ 2 := by
        rw [mul_pow]; exact norm_toL2_sq_le v
      have h2pi_nn : (0 : ℝ) ≤ L / (2 * Real.pi) := div_nonneg hL.out.le (by positivity)
      nlinarith [norm_nonneg v.toL2, mul_nonneg h2pi_nn (norm_nonneg v)]) u

/-- Continuous linear equivalence between `PeriodicSolenoidalH1 d L` (endowed with the homogeneous
Dirichlet gradient norm) and `PeriodicSolenoidalSobolev d L 1` (endowed with the full $H^1$
norm). -/
def toSobolevEquiv : PeriodicSolenoidalH1 d L ≃L[ℝ] PeriodicSolenoidalSobolev d L 1 :=
  let K : ℝ := Real.sqrt (1 + (L / (2 * Real.pi)) ^ 2)
  have hK_nn : 0 ≤ K := Real.sqrt_nonneg _
  let fwd : PeriodicSolenoidalH1 d L →L[ℝ] PeriodicSolenoidalSobolev d L 1 :=
    LinearMap.mkContinuous
      ({ toFun := fun (u : PeriodicSolenoidalH1 d L) ↦
            (⟨u.val, (mem_periodicSolenoidalSobolevSubmodule_iff _).2 u.mem⟩ :
              PeriodicSolenoidalSobolev d L 1)
         map_add' := fun _ _ ↦ Subtype.ext rfl
         map_smul' := fun _ _ ↦ Subtype.ext rfl } :
        PeriodicSolenoidalH1 d L →ₗ[ℝ] PeriodicSolenoidalSobolev d L 1)
      K fun u ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        have hsq : ‖(⟨u.val, (mem_periodicSolenoidalSobolevSubmodule_iff _).2 u.mem⟩ :
            PeriodicSolenoidalSobolev d L 1)‖ ^ 2 ≤ (K * ‖u‖) ^ 2 := by
          change ‖u.val‖ ^ 2 ≤ _
          rw [PiLp.norm_sq_eq_of_L2]
          simp_rw [norm_sq_one_eq_L2_add_periodicGradEnergy]
          rw [Finset.sum_add_distrib, ← periodicVecGradEnergy_def,
            ← norm_sq_eq_periodicVecGradEnergy,
            show ∑ i : Fin d, ‖PeriodicSobolev.toL2 (u.val.ofLp i)‖ ^ 2 = ‖u.toL2‖ ^ 2 by
              change _ = ‖(u.toL2 : PeriodicVecL2 d L)‖ ^ 2
              rw [coe_toL2, PiLp.norm_sq_eq_of_L2]
              rfl]
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          linarith [norm_toL2_sq_le u]
        nlinarith [norm_nonneg (⟨u.val, (mem_periodicSolenoidalSobolevSubmodule_iff _).2 u.mem⟩ :
            PeriodicSolenoidalSobolev d L 1),
          mul_nonneg hK_nn (norm_nonneg u)]
  let inv : PeriodicSolenoidalSobolev d L 1 →L[ℝ] PeriodicSolenoidalH1 d L :=
    LinearMap.mkContinuous
      ({ toFun := fun (u : PeriodicSolenoidalSobolev d L 1) ↦
            ⟨u.val, (mem_periodicSolenoidalSobolevSubmodule_iff _).1 u.property⟩
         map_add' := fun _ _ ↦ PeriodicSolenoidalH1.ext rfl
         map_smul' := fun _ _ ↦ PeriodicSolenoidalH1.ext rfl } :
        PeriodicSolenoidalSobolev d L 1 →ₗ[ℝ] PeriodicSolenoidalH1 d L)
      1 fun u ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [one_mul]
        have hsq : ‖(⟨u.val, (mem_periodicSolenoidalSobolevSubmodule_iff _).1 u.property⟩ :
            PeriodicSolenoidalH1 d L)‖ ^ 2 ≤ ‖u‖ ^ 2 := by
          rw [norm_sq_eq_periodicVecGradEnergy, periodicVecGradEnergy_def]
          change _ ≤ ‖u.val‖ ^ 2
          rw [PiLp.norm_sq_eq_of_L2]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          linarith [norm_sq_one_eq_L2_add_periodicGradEnergy (u.val.ofLp i),
            sq_nonneg ‖PeriodicSobolev.toL2 (u.val.ofLp i)‖]
        nlinarith [norm_nonneg (⟨u.val,
            (mem_periodicSolenoidalSobolevSubmodule_iff _).1 u.property⟩ :
            PeriodicSolenoidalH1 d L), norm_nonneg u]
  ContinuousLinearEquiv.ofContinuousLinearMap fwd inv
    (ContinuousLinearMap.ext fun _ ↦ Subtype.ext rfl)
    (ContinuousLinearMap.ext fun _ ↦ PeriodicSolenoidalH1.ext rfl)

/-- Norm identity `‖toSobolevEquiv u‖² = ‖u.toL2‖² + ‖u‖²`. -/
theorem norm_toSobolevEquiv_sq (u : PeriodicSolenoidalH1 d L) :
    ‖toSobolevEquiv u‖ ^ 2 = ‖u.toL2‖ ^ 2 + ‖u‖ ^ 2 := by
  have hval : (toSobolevEquiv u).val = u.val := rfl
  change ‖(toSobolevEquiv u).val‖ ^ 2 = _
  rw [hval, PiLp.norm_sq_eq_of_L2]
  simp_rw [norm_sq_one_eq_L2_add_periodicGradEnergy]
  rw [Finset.sum_add_distrib, ← periodicVecGradEnergy_def, ← norm_sq_eq_periodicVecGradEnergy]
  congr 1
  exact (PeriodicSolenoidalL2.norm_sq_eq u.toL2).symm

/-- Completeness of `PeriodicSolenoidalH1 d L` inherited from
`PeriodicSolenoidalSobolev d L 1`. -/
instance instCompleteSpace : CompleteSpace (PeriodicSolenoidalH1 d L) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hc : CauchySeq ((toSobolevEquiv (d := d) (L := L)).toContinuousLinearMap ∘ u) :=
    (toSobolevEquiv (d := d) (L := L)).toContinuousLinearMap.uniformContinuous.comp_cauchySeq hu
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨toSobolevEquiv.symm v, ?_⟩
  exact ((toSobolevEquiv.symm.continuous.tendsto v).comp hv).congr fun n ↦
    toSobolevEquiv.symm_apply_apply (u n)

end PeriodicSolenoidalH1

end VectorSolenoidalSpaces

end UnitAddTorus

