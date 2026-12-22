/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.PeriodicDispersive.Resolvent
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import Mathlib.Topology.UniformSpace.UniformEmbedding
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Periodic Bounded-Function Flows and Resolvent Flux Operators

This module sets up the Banach space `PeriodicDispersive.periodicC0 T` of `T`-periodic bounded
continuous functions on `ℝ`, constructs bounded linear resolvent flux operators `∂ₓ (1 - μ ∂ₓ²)⁻¹`
and `∂ₓ (1 + ∂ₓ⁴)⁻¹` via zero-derivative first-order periodic resolvents, and establishes a
parametric `C^∞` smoothing bootstrap for global Picard--Lindelöf flows of regularized dispersive
ODEs.

## Main declarations

* `PeriodicDispersive.periodicC0`: the closed submodule of `T`-periodic functions in `ℝ →ᵇ ℝ`,
  with `mem_periodicC0_iff` and `completeSpace_periodicC0`.
* `PeriodicDispersive.firstOrderResolventCLM`, `PeriodicDispersive.helmholtzFluxCLM`,
  `PeriodicDispersive.biharmonicFluxCLM`: bounded linear periodic resolvent and flux operators on
  `ℝ →ᵇ ℂ` and `ℝ →ᵇ ℝ`.
* `PeriodicDispersive.deriv_periodicHelmholtzInv` and
  `PeriodicDispersive.deriv_periodicBiharmonicInv`: explicit derivative formulas for periodic
  Helmholtz and biharmonic inverses.
* `PeriodicDispersive.smooth_of_dispersive_ode`: global `C^∞` periodic flow existence from
  smoothing flux-derivative bounds on a compactly supported nonlinearity.

## Source correspondence

Semigroup/ODE flow infrastructure on bounded periodic functions for regularized nonlinear
dispersive PDEs, combining Picard--Lindelöf global existence in `C⁰(ℝ / Tℤ)` with resolvent
smoothing and planar partial-derivative bootstrapping.

## References

* Qifeng Zhang, Tong Yan, Guang-hua Gao, *The energy method for high-order invariants in shallow
  water wave equations*, arXiv:2301.00990 (2023) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ContDiff NNReal

namespace PeriodicDispersive

/-! ### Section 1: Closed Banach subspace of `T`-periodic bounded continuous functions -/

/-- The submodule of `T`-periodic bounded continuous real functions on `ℝ`. -/
def periodicC0 (T : ℝ) : Submodule ℝ (ℝ →ᵇ ℝ) where
  carrier := {f | Function.Periodic f T}
  add_mem' hf hg x := by simp [hf x, hg x]
  zero_mem' x := by simp
  smul_mem' c f hf x := by simp [hf x]

/-- Definitional equality for `periodicC0`. -/
theorem periodicC0_def (T : ℝ) :
    (periodicC0 T : Set (ℝ →ᵇ ℝ)) = {f : ℝ →ᵇ ℝ | Function.Periodic f T} := by
  rw [periodicC0]
  rfl

/-- Membership characterization in `periodicC0 T`. -/
@[simp, grind =]
theorem mem_periodicC0_iff {T : ℝ} {f : ℝ →ᵇ ℝ} :
    f ∈ periodicC0 T ↔ Function.Periodic f T := Iff.rfl

private lemma isClosed_periodicC0 (T : ℝ) : IsClosed (periodicC0 T : Set (ℝ →ᵇ ℝ)) := by
  have heq : (periodicC0 T : Set (ℝ →ᵇ ℝ)) =
      ⋂ x : ℝ, {f : ℝ →ᵇ ℝ | f (x + T) = f x} := by
    ext f
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    rfl
  rw [heq]
  exact isClosed_iInter fun x ↦
    isClosed_eq (continuous_eval_const (x + T)) (continuous_eval_const x)

/-- Completeness of the Banach subspace `periodicC0 T` under the uniform norm. -/
theorem completeSpace_periodicC0 (T : ℝ) : CompleteSpace (periodicC0 T) :=
  completeSpace_coe_iff_isComplete.mpr (isClosed_periodicC0 T).isComplete

private lemma periodic_to_periodicC0 {T : ℝ} {f : ℝ → ℝ} (hper : Function.Periodic f T)
    (hf : Continuous f) (hT : 0 < T) :
    ∃ g : periodicC0 T, ∀ x, (g : ℝ →ᵇ ℝ) x = f x := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) T) hf.continuousOn
  have hbd : ∀ x : ℝ, ‖f x‖ ≤ max C 0 := fun x ↦ by
    obtain ⟨y, hy, hxy⟩ := hper.exists_mem_Ico hT x 0
    rw [zero_add] at hy
    rw [hxy]
    exact (hC y (Set.Ico_subset_Icc_self hy)).trans (le_max_left C 0)
  let g0 : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup f hf (max C 0) hbd
  refine ⟨⟨g0, fun x ↦ ?_⟩, fun x ↦ rfl⟩
  exact hper x

/-! ### Section 2: Bounded linear resolvent and dispersive flux operators -/

private lemma firstOrderResolvent_norm_bound (ζ : ℂ) (T : ℝ) (f : ℝ →ᵇ ℂ) (x : ℝ) :
    ‖firstOrderPeriodicResolvent ζ T f x‖ ≤
      (‖(1 - Complex.exp (-ζ * T))⁻¹‖ * |T| * Real.exp (|ζ.re| * |T|)) * ‖f‖ := by
  rw [firstOrderPeriodicResolvent_apply]
  have hconv : (Complex.exp (ζ * x) / (1 - Complex.exp (-ζ * T))) *
      ∫ y in x..(x + T), Complex.exp (-ζ * y) * f y =
      (1 - Complex.exp (-ζ * T))⁻¹ *
        ∫ z in (0 : ℝ)..T, Complex.exp (-ζ * z) * f (x + z) := by
    have hint : (∫ y in x..(x + T), Complex.exp (-ζ * y) * f y) =
        Complex.exp (-ζ * x) * ∫ z in (0 : ℝ)..T, Complex.exp (-ζ * z) * f (x + z) := by
      rw [← intervalIntegral.integral_const_mul]
      have hcomp := intervalIntegral.integral_comp_add_left
        (fun y : ℝ ↦ Complex.exp (-ζ * y) * f y) x (a := 0) (b := T)
      rw [add_zero] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun z _ ↦ ?_
      have hexp : Complex.exp (-ζ * ((x + z : ℝ) : ℂ)) =
          Complex.exp (-ζ * x) * Complex.exp (-ζ * z) := by
        push_cast
        rw [mul_add, Complex.exp_add]
      rw [hexp, mul_assoc]
    rw [hint]
    have hzero : ζ * (x : ℂ) + -ζ * (x : ℂ) = 0 := by ring
    have hcancel : Complex.exp (ζ * x) * Complex.exp (-ζ * x) = 1 := by
      rw [← Complex.exp_add, hzero, Complex.exp_zero]
    calc (Complex.exp (ζ * x) / (1 - Complex.exp (-ζ * T))) *
          (Complex.exp (-ζ * x) * ∫ z in (0 : ℝ)..T, Complex.exp (-ζ * z) * f (x + z))
        = (1 - Complex.exp (-ζ * T))⁻¹ *
            ((Complex.exp (ζ * x) * Complex.exp (-ζ * x)) *
              ∫ z in (0 : ℝ)..T, Complex.exp (-ζ * z) * f (x + z)) := by ring
      _ = (1 - Complex.exp (-ζ * T))⁻¹ *
            ∫ z in (0 : ℝ)..T, Complex.exp (-ζ * z) * f (x + z) := by rw [hcancel, one_mul]
  rw [hconv, norm_mul]
  have hz_bound : ∀ z ∈ Set.uIcc (0 : ℝ) T,
      ‖Complex.exp (-ζ * z) * f (x + z)‖ ≤ Real.exp (|ζ.re| * |T|) * ‖f‖ := fun z hz ↦ by
    have hz_abs : |z| ≤ |T| := by
      rcases Set.mem_uIcc.mp hz with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rw [abs_le] <;> constructor <;> linarith [le_abs_self T, neg_le_abs T, abs_nonneg T]
    have hexp : ‖Complex.exp (-ζ * z)‖ ≤ Real.exp (|ζ.re| * |T|) := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      have hre : (-ζ * (z : ℂ)).re = -ζ.re * z := by simp
      rw [hre]
      calc -ζ.re * z ≤ |(-ζ.re) * z| := le_abs_self _
        _ = |ζ.re| * |z| := by rw [abs_mul, abs_neg]
        _ ≤ |ζ.re| * |T| := mul_le_mul_of_nonneg_left hz_abs (abs_nonneg _)
    rw [norm_mul]
    exact mul_le_mul hexp (f.norm_coe_le_norm (x + z)) (norm_nonneg _) (Real.exp_pos _).le
  have hint_le : ‖∫ z in (0 : ℝ)..T, Complex.exp (-ζ * z) * f (x + z)‖ ≤
      (Real.exp (|ζ.re| * |T|) * ‖f‖) * |T - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun z hz ↦
      hz_bound z (Set.uIoc_subset_uIcc hz)
  rw [sub_zero] at hint_le
  calc ‖(1 - Complex.exp (-ζ * T))⁻¹‖ * ‖∫ z in (0 : ℝ)..T, Complex.exp (-ζ * z) * f (x + z)‖
      ≤ ‖(1 - Complex.exp (-ζ * T))⁻¹‖ * ((Real.exp (|ζ.re| * |T|) * ‖f‖) * |T|) :=
        mul_le_mul_of_nonneg_left hint_le (norm_nonneg _)
    _ = (‖(1 - Complex.exp (-ζ * T))⁻¹‖ * |T| * Real.exp (|ζ.re| * |T|)) * ‖f‖ := by ring

/-- The complex first-order periodic resolvent `(ζ - ∂ₓ)⁻¹` as a bounded `ℂ`-linear operator on
`ℝ →ᵇ ℂ` when `T ≠ 0`. -/
def firstOrderResolventCLM (ζ : ℂ) (T : ℝ) (hT : T ≠ 0) :
    (ℝ →ᵇ ℂ) →L[ℂ] (ℝ →ᵇ ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ BoundedContinuousFunction.ofNormedAddCommGroup
        (firstOrderPeriodicResolvent ζ T f)
        (by
          have hcd0 : ContDiffOn ℝ (0 : ℕ) (Function.uncurry fun _ : ℝ ↦ (f : ℝ → ℂ))
              (Set.univ ×ˢ Set.univ) :=
            contDiffOn_zero.mpr (f.continuous.comp continuous_snd).continuousOn
          have hres := contDiffOn_firstOrderPeriodicResolvent_prod (I := Set.univ)
            isOpen_univ hT (ζ := ζ) hcd0 (u := fun _ ↦ (f : ℝ → ℂ))
          have hcont : Continuous (fun p : ℝ × ℝ ↦ firstOrderPeriodicResolvent ζ T f p.2) :=
            (contDiff_zero (𝕜 := ℝ)).mp (contDiffOn_univ.mp (by simpa using hres))
          exact hcont.comp ((continuous_const (y := (0 : ℝ))).prodMk continuous_id))
        _ (firstOrderResolvent_norm_bound ζ T f)
      map_add' := fun f g ↦ by
        ext x
        change firstOrderPeriodicResolvent ζ T (⇑(f + g)) x =
          firstOrderPeriodicResolvent ζ T f x + firstOrderPeriodicResolvent ζ T g x
        simp only [firstOrderPeriodicResolvent_apply]
        have hf_int : IntervalIntegrable (fun y ↦ Complex.exp (-ζ * y) * f y) volume x (x + T) :=
          ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
            f.continuous).intervalIntegrable x (x + T)
        have hg_int : IntervalIntegrable (fun y ↦ Complex.exp (-ζ * y) * g y) volume x (x + T) :=
          ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
            g.continuous).intervalIntegrable x (x + T)
        have hadd : (fun y : ℝ ↦ Complex.exp (-ζ * y) * (f + g) y) =
            fun y : ℝ ↦ Complex.exp (-ζ * y) * f y + Complex.exp (-ζ * y) * g y := by
          ext y
          simp [mul_add]
        rw [hadd, intervalIntegral.integral_add hf_int hg_int, mul_add]
      map_smul' := fun c f ↦ by
        ext x
        change firstOrderPeriodicResolvent ζ T (⇑(c • f)) x =
          c • firstOrderPeriodicResolvent ζ T f x
        simp only [firstOrderPeriodicResolvent_apply, FunLike.coe_smul,
          Pi.smul_apply, smul_eq_mul]
        have hsmul : (fun y : ℝ ↦ Complex.exp (-ζ * y) * (c * f y)) =
            fun y : ℝ ↦ c * (Complex.exp (-ζ * y) * f y) := by
          ext y
          ring
        rw [hsmul, intervalIntegral.integral_const_mul]
        ring }
    (‖(1 - Complex.exp (-ζ * T))⁻¹‖ * |T| * Real.exp (|ζ.re| * |T|)) fun f ↦
      BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity)
        (firstOrderResolvent_norm_bound ζ T f)

/-- Pointwise evaluation of `firstOrderResolventCLM`. -/
@[simp, grind =]
theorem firstOrderResolventCLM_apply (ζ : ℂ) (T : ℝ) (hT : T ≠ 0)
    (f : ℝ →ᵇ ℂ) (x : ℝ) :
    firstOrderResolventCLM ζ T hT f x = firstOrderPeriodicResolvent ζ T f x := by
  simp only [firstOrderResolventCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    AddHom.coe_mk, BoundedContinuousFunction.coe_ofNormedAddCommGroup]

private lemma coe_firstOrderResolventCLM (ζ : ℂ) (T : ℝ) (hT : T ≠ 0)
    (f : ℝ →ᵇ ℂ) :
    ⇑(firstOrderResolventCLM ζ T hT f) = firstOrderPeriodicResolvent ζ T f :=
  funext (firstOrderResolventCLM_apply ζ T hT f)

private def ofRealBCFCLM : (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℂ) :=
  Complex.ofRealCLM.compLeftContinuousBounded ℝ

private def reBCFCLM : (ℝ →ᵇ ℂ) →L[ℝ] (ℝ →ᵇ ℝ) :=
  Complex.reCLM.compLeftContinuousBounded ℝ

private lemma ofRealBCFCLM_apply (f : ℝ →ᵇ ℝ) (x : ℝ) :
    ofRealBCFCLM f x = (f x : ℂ) := rfl

private lemma coe_ofRealBCFCLM (f : ℝ →ᵇ ℝ) :
    ⇑(ofRealBCFCLM f) = fun y ↦ (f y : ℂ) := rfl

private lemma reBCFCLM_apply (f : ℝ →ᵇ ℂ) (x : ℝ) :
    reBCFCLM f x = (f x).re := rfl

/-- Derivative formula for the periodic Helmholtz inverse `(1 - μ ∂ₓ²)⁻¹ f` (`μ > 0`, `T ≠ 0`) on
continuous `T`-periodic functions, without differentiating `f`. -/
theorem deriv_periodicHelmholtzInv {μ T : ℝ} (hμ : 0 < μ) (hT : T ≠ 0)
    {f : ℝ → ℝ} (hf : Continuous f) (hper : Function.Periodic f T) (x : ℝ) :
    deriv (periodicHelmholtzInv μ T f) x =
      (Real.sqrt μ)⁻¹ * periodicHelmholtzInv μ T f x +
        μ⁻¹ * realFirstOrderResolvent (-(Real.sqrt μ)⁻¹) T f x := by
  set r : ℝ := (Real.sqrt μ)⁻¹
  have hr : r ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hμ).ne'
  set g : ℝ → ℝ := realFirstOrderResolvent (-r) T f
  have hg_cd : ContDiff ℝ 1 g :=
    contDiff_realFirstOrderResolvent (neg_ne_zero.mpr hr) hT (contDiff_zero.mpr hf) hper
  have hg_per : Function.Periodic g T := periodic_realFirstOrderResolvent hper
  set w : ℝ → ℝ := realFirstOrderResolvent r T g
  have hw_deriv : HasDerivAt w (r * w x - g x) x :=
    hasDerivAt_realFirstOrderResolvent hr hT hg_cd.continuous hg_per x
  have hu_eq : periodicHelmholtzInv μ T f = fun y ↦ -μ⁻¹ * w y := by
    ext y
    exact periodicHelmholtzInv_def μ T f y
  have hu_deriv : HasDerivAt (periodicHelmholtzInv μ T f) (-μ⁻¹ * (r * w x - g x)) x := by
    rw [hu_eq]
    exact hw_deriv.const_mul (-μ⁻¹)
  rw [hu_deriv.deriv]
  change -μ⁻¹ * (r * w x - g x) = r * periodicHelmholtzInv μ T f x + μ⁻¹ * g x
  rw [periodicHelmholtzInv_def μ T f x]
  ring

/-- The periodic Helmholtz flux operator `∂ₓ (1 - μ ∂ₓ²)⁻¹` (`T ≠ 0`) as a bounded `ℝ`-linear
operator on `ℝ →ᵇ ℝ`. -/
def helmholtzFluxCLM (μ : ℝ) {T : ℝ} (hT : T ≠ 0) : (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ) :=
  let r : ℝ := (Real.sqrt μ)⁻¹
  let Rneg := reBCFCLM ∘L (firstOrderResolventCLM (-r : ℝ) T hT).restrictScalars ℝ ∘L
    ofRealBCFCLM
  let Rpos := reBCFCLM ∘L (firstOrderResolventCLM (r : ℝ) T hT).restrictScalars ℝ ∘L
    ofRealBCFCLM
  let Hinv := (-μ⁻¹) • (Rpos ∘L Rneg)
  r • Hinv + μ⁻¹ • Rneg

/-- Evaluation formula for `helmholtzFluxCLM`: on any `T`-periodic `f : ℝ →ᵇ ℝ` (`μ > 0`, `T ≠ 0`),
it equals `∂ₓ (1 - μ ∂ₓ²)⁻¹ f` pointwise. -/
theorem helmholtzFluxCLM_apply {μ T : ℝ} (hμ : 0 < μ) (hT : T ≠ 0)
    {f : ℝ →ᵇ ℝ} (hper : Function.Periodic f T) (x : ℝ) :
    helmholtzFluxCLM μ hT f x = deriv (periodicHelmholtzInv μ T f) x := by
  rw [deriv_periodicHelmholtzInv hμ hT f.continuous hper x]
  simp only [helmholtzFluxCLM, add_apply, smul_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, reBCFCLM_apply, ContinuousLinearMap.coe_restrictScalars', smul_eq_mul,
    coe_firstOrderResolventCLM, coe_ofRealBCFCLM]
  simp only [periodicHelmholtzInv_def, realFirstOrderResolvent_apply]

/-- `helmholtzFluxCLM` preserves `T`-periodicity (`μ > 0`, `T ≠ 0`). -/
theorem periodic_helmholtzFluxCLM {μ T : ℝ} (hμ : 0 < μ) (hT : T ≠ 0)
    {f : ℝ →ᵇ ℝ} (hper : Function.Periodic f T) :
    Function.Periodic (helmholtzFluxCLM μ hT f) T := fun x ↦ by
  have h1 : ∀ y, helmholtzFluxCLM μ hT f y = deriv (periodicHelmholtzInv μ T f) y :=
    helmholtzFluxCLM_apply hμ hT hper
  rw [h1 (x + T), h1 x]
  exact (periodic_periodicHelmholtzInv hper).deriv x

private def biharmonicMidCLM (T : ℝ) (hT : T ≠ 0) : (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℂ) :=
  let ζ₀ : ℂ := ⟨1 / Real.sqrt 2, 1 / Real.sqrt 2⟩
  let ζ₁ : ℂ := ⟨-(1 / Real.sqrt 2), 1 / Real.sqrt 2⟩
  ((firstOrderResolventCLM (-ζ₁) T hT ∘L
    firstOrderResolventCLM ζ₀ T hT ∘L
    firstOrderResolventCLM (-ζ₀) T hT).restrictScalars ℝ) ∘L ofRealBCFCLM

/-- Derivative formula for the periodic biharmonic inverse `(1 + ∂ₓ⁴)⁻¹ f` (`T ≠ 0`) on
continuous `T`-periodic functions, without differentiating `f`. -/
theorem deriv_periodicBiharmonicInv {T : ℝ} (hT : T ≠ 0)
    {f : ℝ → ℝ} (hf : Continuous f) (hper : Function.Periodic f T) (x : ℝ) :
    let ζ₀ : ℂ := ⟨1 / Real.sqrt 2, 1 / Real.sqrt 2⟩
    let ζ₁ : ℂ := ⟨-(1 / Real.sqrt 2), 1 / Real.sqrt 2⟩
    let v : ℝ → ℂ := firstOrderPeriodicResolvent ζ₀ T
      (firstOrderPeriodicResolvent (-ζ₀) T (fun y ↦ (f y : ℂ)))
    let gMid : ℝ → ℂ := firstOrderPeriodicResolvent (-ζ₁) T v
    let w : ℝ → ℂ := firstOrderPeriodicResolvent ζ₁ T gMid
    deriv (periodicBiharmonicInv T f) x = (ζ₁ * w x - gMid x).re := by
  set ζ₀ : ℂ := ⟨1 / Real.sqrt 2, 1 / Real.sqrt 2⟩
  set ζ₁ : ℂ := ⟨-(1 / Real.sqrt 2), 1 / Real.sqrt 2⟩
  have hζ₀ : ζ₀.re ≠ 0 := by positivity
  have hnegζ₀ : (-ζ₀).re ≠ 0 := by simp [ζ₀]
  have hζ₁ : ζ₁.re ≠ 0 := neg_ne_zero.mpr (by positivity)
  have hnegζ₁ : (-ζ₁).re ≠ 0 := by simp [ζ₁]
  set fC : ℝ → ℂ := fun y ↦ (f y : ℂ)
  have hfC_cont : Continuous fC := Complex.continuous_ofReal.comp hf
  have hfC_per : Function.Periodic fC T := fun y ↦ by simp [fC, hper y]
  set r0 : ℝ → ℂ := firstOrderPeriodicResolvent (-ζ₀) T fC
  have hr0_cont : Continuous r0 :=
    (contDiff_firstOrderPeriodicResolvent (n := 0) hnegζ₀ hT (contDiff_zero.mpr hfC_cont)
      hfC_per).continuous
  have hr0_per : Function.Periodic r0 T := periodic_firstOrderPeriodicResolvent hfC_per
  set v : ℝ → ℂ := firstOrderPeriodicResolvent ζ₀ T r0
  have hv_cont : Continuous v :=
    (contDiff_firstOrderPeriodicResolvent (n := 0) hζ₀ hT (contDiff_zero.mpr hr0_cont)
      hr0_per).continuous
  have hv_per : Function.Periodic v T := periodic_firstOrderPeriodicResolvent hr0_per
  set gMid : ℝ → ℂ := firstOrderPeriodicResolvent (-ζ₁) T v
  have hg_cont : Continuous gMid :=
    (contDiff_firstOrderPeriodicResolvent (n := 0) hnegζ₁ hT (contDiff_zero.mpr hv_cont)
      hv_per).continuous
  have hg_per : Function.Periodic gMid T := periodic_firstOrderPeriodicResolvent hv_per
  set w : ℝ → ℂ := firstOrderPeriodicResolvent ζ₁ T gMid
  have hw_deriv : HasDerivAt w (ζ₁ * w x - gMid x) x :=
    hasDerivAt_firstOrderPeriodicResolvent hζ₁ hT hg_cont hg_per x
  have hu_eq : periodicBiharmonicInv T f = fun y ↦ (w y).re := by
    ext y
    exact periodicBiharmonicInv_def T f y
  have hu_deriv : HasDerivAt (periodicBiharmonicInv T f) ((ζ₁ * w x - gMid x).re) x := by
    rw [hu_eq]
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hw_deriv
  exact hu_deriv.deriv

/-- The periodic biharmonic flux operator `∂ₓ (1 + ∂ₓ⁴)⁻¹` (`T ≠ 0`) as a bounded `ℝ`-linear
operator on `ℝ →ᵇ ℝ`. -/
def biharmonicFluxCLM (T : ℝ) (hT : T ≠ 0) : (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ) :=
  let ζ₁ : ℂ := ⟨-(1 / Real.sqrt 2), 1 / Real.sqrt 2⟩
  let Rζ₁ := firstOrderResolventCLM ζ₁ T hT
  reBCFCLM ∘L ((ζ₁ • Rζ₁ - ContinuousLinearMap.id ℂ _).restrictScalars ℝ) ∘L
    biharmonicMidCLM T hT

/-- Evaluation formula for `biharmonicFluxCLM`: on any `T`-periodic `f : ℝ →ᵇ ℝ`, it equals
`∂ₓ (1 + ∂ₓ⁴)⁻¹ f` pointwise. -/
theorem biharmonicFluxCLM_apply {T : ℝ} (hT : T ≠ 0) {f : ℝ →ᵇ ℝ}
    (hper : Function.Periodic f T) (x : ℝ) :
    biharmonicFluxCLM T hT f x = deriv (periodicBiharmonicInv T f) x := by
  rw [deriv_periodicBiharmonicInv hT f.continuous hper x]
  simp only [biharmonicFluxCLM, biharmonicMidCLM, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.coe_restrictScalars', sub_apply,
    ContinuousLinearMap.id_apply, smul_apply, reBCFCLM_apply, smul_eq_mul,
    coe_firstOrderResolventCLM, coe_ofRealBCFCLM]

/-- `biharmonicFluxCLM` preserves `T`-periodicity. -/
theorem periodic_biharmonicFluxCLM {T : ℝ} (hT : T ≠ 0) {f : ℝ →ᵇ ℝ}
    (hper : Function.Periodic f T) :
    Function.Periodic (biharmonicFluxCLM T hT f) T := fun x ↦ by
  have h1 : ∀ y, biharmonicFluxCLM T hT f y = deriv (periodicBiharmonicInv T f) y :=
    biharmonicFluxCLM_apply hT hper
  rw [h1 (x + T), h1 x]
  exact (periodic_periodicBiharmonicInv hper).deriv x

/-! ### Section 3: Planar differentiability and global `C^∞` smoothing bootstrap -/

private lemma hasFDerivAt_of_partials_continuous {f f_t f_x : ℝ × ℝ → ℝ}
    (ht : ∀ p : ℝ × ℝ, HasDerivAt (fun s ↦ f (s, p.2)) (f_t p) p.1)
    (hx : ∀ p : ℝ × ℝ, HasDerivAt (fun y ↦ f (p.1, y)) (f_x p) p.2)
    (ht_cont : Continuous f_t) (hx_cont : Continuous f_x) (p₀ : ℝ × ℝ) :
    HasFDerivAt f
      (f_t p₀ • ContinuousLinearMap.fst ℝ ℝ ℝ + f_x p₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) p₀ := by
  let L : ℝ × ℝ →L[ℝ] ℝ :=
    f_t p₀ • ContinuousLinearMap.fst ℝ ℝ ℝ + f_x p₀ • ContinuousLinearMap.snd ℝ ℝ ℝ
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.continuousAt_iff.mp ht_cont.continuousAt (ε / 2)
    (half_pos hε)
  obtain ⟨δ₂, hδ₂, hδ₂_sub⟩ := Metric.continuousAt_iff.mp hx_cont.continuousAt (ε / 2)
    (half_pos hε)
  set δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  refine Metric.eventually_nhds_iff_ball.mpr ⟨δ, hδ, fun h hh ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
    max_lt_iff] at hh
  have uicc_sub_abs : ∀ {a b s : ℝ}, s ∈ Set.uIcc a (a + b) → |s - a| ≤ |b| := by
    intro a b s hs
    rw [abs_le]
    rcases Set.mem_uIcc.mp hs with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩ <;>
      constructor <;> linarith [neg_abs_le b, le_abs_self b, abs_nonneg b]
  have h_hor : |f (p₀.1 + h.1, p₀.2) - f p₀ - h.1 * f_t p₀| ≤ (ε / 2) * |h.1| := by
    let g₁ : ℝ → ℝ := fun s ↦ f (s, p₀.2) - s * f_t p₀
    have hg₁ : ∀ s, DifferentiableAt ℝ g₁ s := fun s ↦
      ((ht (s, p₀.2)).sub ((hasDerivAt_id s).mul_const (f_t p₀))).differentiableAt
    have hg₁_d : ∀ s ∈ Set.uIcc p₀.1 (p₀.1 + h.1), |deriv g₁ s| ≤ ε / 2 := fun s hs ↦ by
      have hd : deriv g₁ s = f_t (s, p₀.2) - f_t p₀ :=
        ((ht (s, p₀.2)).sub (by simpa using (hasDerivAt_id s).mul_const (f_t p₀))).deriv
      rw [hd]
      have hs_dist : dist (s, p₀.2) p₀ < δ₁ := by
        rw [Prod.dist_eq, dist_self, max_eq_left (abs_nonneg _), Real.dist_eq]
        exact (uicc_sub_abs hs).trans_lt (hh.1.trans_le (min_le_left _ _))
      exact (hδ₁_sub hs_dist).le
    have hmvt := (convex_uIcc p₀.1 (p₀.1 + h.1)).norm_image_sub_le_of_norm_deriv_le
      (fun s _ ↦ hg₁ s) hg₁_d Set.left_mem_uIcc Set.right_mem_uIcc
    have hleft : g₁ (p₀.1 + h.1) - g₁ p₀.1 = f (p₀.1 + h.1, p₀.2) - f p₀ - h.1 * f_t p₀ := by
      simp only [g₁]; ring
    simpa [hleft, Real.norm_eq_abs, add_sub_cancel_left] using hmvt
  have h_ver : |f (p₀.1 + h.1, p₀.2 + h.2) - f (p₀.1 + h.1, p₀.2) - h.2 * f_x p₀| ≤
      (ε / 2) * |h.2| := by
    let g₂ : ℝ → ℝ := fun y ↦ f (p₀.1 + h.1, y) - y * f_x p₀
    have hg₂ : ∀ y, DifferentiableAt ℝ g₂ y := fun y ↦
      ((hx (p₀.1 + h.1, y)).sub ((hasDerivAt_id y).mul_const (f_x p₀))).differentiableAt
    have hg₂_d : ∀ y ∈ Set.uIcc p₀.2 (p₀.2 + h.2), |deriv g₂ y| ≤ ε / 2 := fun y hy ↦ by
      have hd : deriv g₂ y = f_x (p₀.1 + h.1, y) - f_x p₀ :=
        ((hx (p₀.1 + h.1, y)).sub (by simpa using (hasDerivAt_id y).mul_const (f_x p₀))).deriv
      rw [hd]
      have hy_dist : dist (p₀.1 + h.1, y) p₀ < δ₂ := by
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, add_sub_cancel_left]
        exact ⟨hh.1.trans_le (min_le_right _ _),
          (uicc_sub_abs hy).trans_lt (hh.2.trans_le (min_le_right _ _))⟩
      exact (hδ₂_sub hy_dist).le
    have hmvt := (convex_uIcc p₀.2 (p₀.2 + h.2)).norm_image_sub_le_of_norm_deriv_le
      (fun y _ ↦ hg₂ y) hg₂_d Set.left_mem_uIcc Set.right_mem_uIcc
    have hleft : g₂ (p₀.2 + h.2) - g₂ p₀.2 =
        f (p₀.1 + h.1, p₀.2 + h.2) - f (p₀.1 + h.1, p₀.2) - h.2 * f_x p₀ := by
      simp only [g₂]; ring
    simpa [hleft, Real.norm_eq_abs, add_sub_cancel_left] using hmvt
  have htri : |f (p₀ + h) - f p₀ - L h| ≤
      |f (p₀.1 + h.1, p₀.2 + h.2) - f (p₀.1 + h.1, p₀.2) - h.2 * f_x p₀| +
        |f (p₀.1 + h.1, p₀.2) - f p₀ - h.1 * f_t p₀| := by
    have hsplit : f (p₀ + h) - f p₀ - L h =
        (f (p₀.1 + h.1, p₀.2 + h.2) - f (p₀.1 + h.1, p₀.2) - h.2 * f_x p₀) +
          (f (p₀.1 + h.1, p₀.2) - f p₀ - h.1 * f_t p₀) := by
      have hp : p₀ + h = (p₀.1 + h.1, p₀.2 + h.2) := rfl
      rw [hp]
      simp only [L, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul]
      ring
    rw [hsplit]
    exact abs_add_le _ _
  have hnorm_h : |h.1| ≤ ‖h‖ ∧ |h.2| ≤ ‖h‖ := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact ⟨le_max_left _ _, le_max_right _ _⟩
  rw [Real.norm_eq_abs]
  calc |f (p₀ + h) - f p₀ - L h|
      ≤ (ε / 2) * |h.2| + (ε / 2) * |h.1| := htri.trans (add_le_add h_ver h_hor)
    _ ≤ (ε / 2) * ‖h‖ + (ε / 2) * ‖h‖ := by gcongr; exacts [hnorm_h.2, hnorm_h.1]
    _ = ε * ‖h‖ := by ring

private lemma contDiff_infty_of_smooth_partials {u u_t u_x : ℝ × ℝ → ℝ}
    (hu₀ : Continuous u)
    (hstep : ∀ k : ℕ, ContDiff ℝ k u →
      ContDiff ℝ k u_t ∧ ContDiff ℝ k u_x ∧
        (∀ p, HasDerivAt (fun s ↦ u (s, p.2)) (u_t p) p.1) ∧
        (∀ p, HasDerivAt (fun y ↦ u (p.1, y)) (u_x p) p.2)) :
    ContDiff ℝ ∞ u := by
  rw [contDiff_infty]
  intro k
  induction k with
  | zero => exact contDiff_zero.mpr hu₀
  | succ k ih =>
    obtain ⟨ht_k, hx_k, hdt, hdx⟩ := hstep k ih
    have hfderiv : ∀ p : ℝ × ℝ, HasFDerivAt u
        (u_t p • ContinuousLinearMap.fst ℝ ℝ ℝ + u_x p • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      hasFDerivAt_of_partials_continuous hdt hdx ht_k.continuous hx_k.continuous
    rw [Nat.cast_add_one, contDiff_succ_iff_fderiv_apply]
    refine ⟨fun p ↦ (hfderiv p).differentiableAt, fun h ↦ absurd h (by simp), fun v ↦ ?_⟩
    have hfun : (fun p : ℝ × ℝ ↦ fderiv ℝ u p v) = fun p ↦ v.1 * u_t p + v.2 * u_x p := by
      ext p
      rw [(hfderiv p).fderiv]
      simp [smul_eq_mul, mul_comm]
    rw [hfun]
    exact (contDiff_const.mul ht_k).add (contDiff_const.mul hx_k)

private lemma lipschitzWith_of_compact_support_deriv {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    {R : ℝ} (hsupp : ∀ x, R ≤ |x| → F x = 0) :
    ∃ K : ℝ≥0, LipschitzWith K F := by
  have hd : Continuous (deriv F) := by
    simpa only [iteratedDeriv_one] using hF.continuous_iteratedDeriv 1 le_rfl
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : ℝ) (R + 1)).exists_bound_of_continuousOn hd.continuousOn
  set K : ℝ≥0 := ⟨max C 0, le_max_right C 0⟩
  refine ⟨K, lipschitzWith_of_nnNorm_deriv_le (hF.differentiable one_ne_zero) fun x ↦ ?_⟩
  rw [← NNReal.coe_le_coe]
  change ‖deriv F x‖ ≤ max C 0
  by_cases hx : |x| ≤ R + 1
  · exact (hC x (by simpa [Metric.mem_closedBall, dist_eq_norm, Real.norm_eq_abs] using hx)).trans
      (le_max_left C 0)
  · push Not at hx
    have h0 : deriv F x = 0 := by
      have hev : F =ᶠ[𝓝 x] 0 := by
        filter_upwards [Metric.ball_mem_nhds x (by linarith : (0 : ℝ) < |x| - (R + 1))] with y hy
        have hlt : |x| - |y| < |x| - (R + 1) := by
          have := abs_sub_abs_le_abs_sub x y
          rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm] at hy
          linarith
        exact hsupp y (by linarith)
      simpa using hev.deriv_eq
    simp [h0]

/-- Global `C^∞` periodic flow existence for an evolution `u_t = -P(F_R ∘ u)` in `periodicC0 T`:
given a bounded linear operator `P` preserving `periodicC0 T` represented pointwise on `T`-periodic
functions by `Φ_op` with spatial derivative `Ψ_op` preserving `C^k` parametric smoothness, the
Picard--Lindelöf global trajectory from `C^∞` `T`-periodic `u₀` produces a global `C^∞` solution. -/
theorem smooth_of_dispersive_ode {T : ℝ} (hT : 0 < T)
    {u₀ : ℝ → ℝ} (hu₀ : ContDiff ℝ ∞ u₀) (hu₀_per : Function.Periodic u₀ T)
    {F_R : ℝ → ℝ} (hF_R : ContDiff ℝ ∞ F_R) {R : ℝ} (hF_R_supp : ∀ y, R ≤ |y| → F_R y = 0)
    (P : (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ)) (hP_mem : ∀ f ∈ periodicC0 T, P f ∈ periodicC0 T)
    (Φ_op Ψ_op : (ℝ → ℝ) → ℝ → ℝ)
    (hΦ_P : ∀ f : ℝ →ᵇ ℝ, Function.Periodic f T → ∀ x, (-P f) x = Φ_op f x)
    (hΨ_deriv : ∀ f : ℝ → ℝ, Continuous f → Function.Periodic f T →
      ∀ x, HasDerivAt (Φ_op f) (Ψ_op f x) x)
    (hΦ_smooth : ∀ (v : ℝ → ℝ → ℝ) (k : ℕ),
      ContDiff ℝ k (Function.uncurry v) → ContDiff ℝ k (fun p : ℝ × ℝ ↦ Φ_op (v p.1) p.2))
    (hΨ_smooth : ∀ (v : ℝ → ℝ → ℝ) (k : ℕ),
      ContDiff ℝ k (Function.uncurry v) → ContDiff ℝ k (fun p : ℝ × ℝ ↦ Ψ_op (v p.1) p.2)) :
    ∃ u : ℝ → ℝ → ℝ,
      ContDiff ℝ ∞ (Function.uncurry u) ∧
      (∀ t, Function.Periodic (u t) T) ∧
      (∀ x, u 0 x = u₀ x) ∧
      (∀ t x, HasDerivAt (fun s ↦ u s x) (Φ_op (fun y ↦ F_R (u t y)) x) t) := by
  have hu₀_c1 : ContDiff ℝ 1 u₀ := hu₀.of_le (by simp)
  obtain ⟨u₀_c0, hu₀_eq⟩ := periodic_to_periodicC0 hu₀_per hu₀_c1.continuous hT
  obtain ⟨K_R, hFR_lip⟩ := lipschitzWith_of_compact_support_deriv (hF_R.of_le (by simp)) hF_R_supp
  let P_c0 : periodicC0 T →L[ℝ] periodicC0 T := P.restrict hP_mem
  let V : periodicC0 T → periodicC0 T := fun f ↦
    -P_c0 ⟨(f : ℝ →ᵇ ℝ).comp F_R hFR_lip, fun x ↦ by simp [f.property x]⟩
  have hV_lip : LipschitzWith (‖P_c0‖₊ * K_R) V :=
    P_c0.lipschitzWith.neg.comp (LipschitzWith.of_dist_le_mul fun f g ↦ by
      change dist ((f : ℝ →ᵇ ℝ).comp F_R hFR_lip) ((g : ℝ →ᵇ ℝ).comp F_R hFR_lip) ≤
        K_R * dist (f : ℝ →ᵇ ℝ) (g : ℝ →ᵇ ℝ)
      exact (BoundedContinuousFunction.lipschitz_comp hFR_lip).dist_le_mul _ _)
  have : CompleteSpace (periodicC0 T) := completeSpace_periodicC0 T
  let γ : ℝ → periodicC0 T := ODE.globalSolution V hV_lip u₀_c0
  let u : ℝ → ℝ → ℝ := fun t x ↦ (γ t : ℝ →ᵇ ℝ) x
  have hγ_cont : Continuous γ := ODE.continuous_globalSolution_apply V hV_lip u₀_c0
  have hV_eq : ∀ (s x : ℝ),
      ((V (γ s) : periodicC0 T) : ℝ →ᵇ ℝ) x = Φ_op (fun y ↦ F_R (u s y)) x := by
    intro s x
    have hper : Function.Periodic ((γ s : ℝ →ᵇ ℝ).comp F_R hFR_lip) T := fun y ↦ by
      simp [(γ s).property y]
    exact hΦ_P _ hper x
  let evalCLM (x : ℝ) : periodicC0 T →L[ℝ] ℝ :=
    (BoundedContinuousFunction.evalCLM ℝ x).comp (periodicC0 T).subtypeL
  have heval_apply : ∀ (f : periodicC0 T) (x : ℝ), evalCLM x f = (f : ℝ →ᵇ ℝ) x := fun _ _ ↦ rfl
  have hu_cont : Continuous (Function.uncurry u) := by
    change Continuous (fun p : ℝ × ℝ ↦ (γ p.1 : ℝ →ᵇ ℝ) p.2)
    exact continuous_eval.comp ((continuous_induced_dom.comp hγ_cont).prodMap continuous_id)
  have hdt : ∀ p : ℝ × ℝ,
      HasDerivAt (fun s ↦ u s p.2) (Φ_op (fun y ↦ F_R (u p.1 y)) p.2) p.1 := fun p ↦ by
    have hγd := ODE.hasDerivAt_globalSolution V hV_lip u₀_c0 p.1
    have hd := (evalCLM p.2).hasFDerivAt.comp_hasDerivAt p.1 hγd
    change HasDerivAt (fun s ↦ u s p.2) (((V (γ p.1) : periodicC0 T) : ℝ →ᵇ ℝ) p.2) p.1 at hd
    rwa [hV_eq p.1 p.2] at hd
  have hu_int : ∀ t x : ℝ, u t x = u₀ x + ∫ s in (0 : ℝ)..t, Φ_op (fun y ↦ F_R (u s y)) x := by
    intro t x
    have hγi := ODE.globalSolution_eq_integral V hV_lip u₀_c0 t
    have hint_V : IntervalIntegrable (fun s ↦ V (γ s)) volume 0 t :=
      (hV_lip.continuous.comp hγ_cont).intervalIntegrable 0 t
    have hcomm := (evalCLM x).intervalIntegral_comp_comm hint_V
    have h0 := congrArg (evalCLM x) hγi
    rw [map_add, ← hcomm, heval_apply u₀_c0 x, hu₀_eq x] at h0
    refine h0.trans ?_
    congr 1
    exact intervalIntegral.integral_congr fun s _ ↦ hV_eq s x
  let Φ : ℝ × ℝ → ℝ := fun p ↦ Φ_op (fun y ↦ F_R (u p.1 y)) p.2
  let Ψ : ℝ × ℝ → ℝ := fun p ↦ Ψ_op (fun y ↦ F_R (u p.1 y)) p.2
  have hFu_cd : ∀ k : ℕ, ContDiff ℝ k (Function.uncurry u) →
      ContDiff ℝ k (Function.uncurry fun s y ↦ F_R (u s y)) := fun k hk ↦
    (hF_R.of_le (by exact_mod_cast le_top)).comp hk
  have hΦ_k : ∀ k : ℕ, ContDiff ℝ k (Function.uncurry u) → ContDiff ℝ k Φ := fun k hk ↦
    hΦ_smooth (fun s y ↦ F_R (u s y)) k (hFu_cd k hk)
  have hΨ_k : ∀ k : ℕ, ContDiff ℝ k (Function.uncurry u) → ContDiff ℝ k Ψ := fun k hk ↦
    hΨ_smooth (fun s y ↦ F_R (u s y)) k (hFu_cd k hk)
  have hΦ_cont : Continuous Φ := (hΦ_k 0 (contDiff_zero.mpr hu_cont)).continuous
  have hΨ_cont : Continuous Ψ := (hΨ_k 0 (contDiff_zero.mpr hu_cont)).continuous
  let u_x : ℝ × ℝ → ℝ := fun p ↦ deriv u₀ p.2 + ∫ σ in (0 : ℝ)..1, p.1 * Ψ (p.1 * σ, p.2)
  have hux_eq : ∀ t x : ℝ, u_x (t, x) = deriv u₀ x + ∫ s in (0 : ℝ)..t, Ψ (s, x) := by
    intro t x
    dsimp only [u_x]
    congr 1
    by_cases ht : t = 0
    · simp [ht]
    · have hsub := intervalIntegral.integral_comp_mul_left (c := t) (fun s ↦ Ψ (s, x)) ht
        (a := 0) (b := 1)
      rw [mul_zero, mul_one, smul_eq_mul] at hsub
      have hint_eq : (∫ σ in (0 : ℝ)..1, t * Ψ (t * σ, x)) = t * ∫ σ in (0 : ℝ)..1, Ψ (t * σ, x) :=
        intervalIntegral.integral_const_mul t _
      rw [hint_eq, hsub]
      field_simp [ht]
  have hdx : ∀ p : ℝ × ℝ, HasDerivAt (fun y ↦ u p.1 y) (u_x p) p.2 := fun p ↦ by
    have h_eq : (fun y ↦ u p.1 y) = fun y ↦ u₀ y + ∫ s in (0 : ℝ)..p.1, Φ (s, y) :=
      funext fun y ↦ hu_int p.1 y
    rw [h_eq, hux_eq p.1 p.2]
    have hu₀_d : HasDerivAt u₀ (deriv u₀ p.2) p.2 :=
      (hu₀_c1.differentiable one_ne_zero p.2).hasDerivAt
    have hΨ_slice : ∀ s y : ℝ, HasDerivAt (fun z ↦ Φ (s, z)) (Ψ (s, y)) y := fun s y ↦ by
      have hf_cont : Continuous (fun z ↦ F_R (u s z)) :=
        hFR_lip.continuous.comp (γ s : ℝ →ᵇ ℝ).continuous
      have hf_per : Function.Periodic (fun z ↦ F_R (u s z)) T := fun z ↦ by
        dsimp only [u]
        rw [(γ s).property z]
      exact hΨ_deriv (fun z ↦ F_R (u s z)) hf_cont hf_per y
    let f : ℝ → ℝ → ℝ := fun y s ↦ Φ (s, y)
    have hf1 : ContinuousOn f.uncurry (Set.univ ×ˢ Set.uIcc 0 p.1) :=
      (hΦ_cont.comp (continuous_snd.prodMk continuous_fst)).continuousOn
    have hf2 : ∀ s ∈ Set.uIcc 0 p.1, DifferentiableOn ℝ (fun y ↦ f y s) Set.univ := fun s _ y _ ↦
      (hΨ_slice s y).differentiableAt.differentiableWithinAt
    have hfderiv_eq : ∀ s y : ℝ, fderiv ℝ (fun z ↦ f z s) y =
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Ψ (s, y)) := fun s y ↦
      (hΨ_slice s y).hasFDerivAt.fderiv
    have hf3 : ContinuousOn (fun q : ℝ × ℝ ↦ fderiv ℝ (fun y ↦ f y q.2) q.1)
        (Set.univ ×ˢ Set.uIcc 0 p.1) := by
      have h_eq' : (fun q : ℝ × ℝ ↦ fderiv ℝ (fun y ↦ f y q.2) q.1) =
          fun q ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Ψ (q.2, q.1)) := by
        funext q
        exact hfderiv_eq q.2 q.1
      rw [h_eq']
      exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp
        (hΨ_cont.comp (continuous_snd.prodMk continuous_fst))).continuousOn
    have hint_fd := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
      (f := f) (μ := volume) (x₀ := p.2) (u := Set.univ) Filter.univ_mem (a := 0) (b := p.1)
      hf1 hf2 hf3
    have hint_d : HasDerivAt (fun y ↦ ∫ s in (0 : ℝ)..p.1, Φ (s, y))
        ((∫ s in (0 : ℝ)..p.1, fderiv ℝ (fun y ↦ f y s) p.2) 1) p.2 := hint_fd.hasDerivAt
    have hfd_int : IntervalIntegrable (fun s ↦ fderiv ℝ (fun y ↦ f y s) p.2) volume 0 p.1 := by
      have hc : Continuous (fun s ↦ fderiv ℝ (fun y ↦ f y s) p.2) := by
        have h_eq' : (fun s ↦ fderiv ℝ (fun y ↦ f y s) p.2) =
            fun s ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Ψ (s, p.2)) := by
          funext s
          exact hfderiv_eq s p.2
        rw [h_eq']
        exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp
          (hΨ_cont.comp (continuous_id.prodMk continuous_const))
      exact hc.intervalIntegrable 0 p.1
    have heval_comm := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).intervalIntegral_comp_comm hfd_int
    have hint_rhs : (∫ s in (0 : ℝ)..p.1, fderiv ℝ (fun y ↦ f y s) p.2) 1 =
        ∫ s in (0 : ℝ)..p.1, Ψ (s, p.2) := by
      change (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))
        (∫ s in (0 : ℝ)..p.1, fderiv ℝ (fun y ↦ f y s) p.2) = _
      rw [← heval_comm]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      change fderiv ℝ (fun y ↦ f y s) p.2 1 = Ψ (s, p.2)
      rw [hfderiv_eq s p.2]
      simp
    rw [hint_rhs] at hint_d
    exact hu₀_d.fun_add hint_d
  have hsmooth : ContDiff ℝ ∞ (Function.uncurry u) := by
    refine contDiff_infty_of_smooth_partials hu_cont fun k hk ↦ ⟨hΦ_k k hk, ?_, hdt, hdx⟩
    have hu₀_d : ContDiff ℝ k (deriv u₀) := by
      have hu₀_all : ContDiff ℝ ∞ (deriv u₀) := (contDiff_infty_iff_deriv.mp hu₀).2
      exact hu₀_all.of_le (by exact_mod_cast le_top)
    have hcomp_map : ContDiff ℝ (k : ℕ∞) (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1 * q.2, q.1.2)) :=
      (((contDiff_fst.comp contDiff_fst).mul contDiff_snd).prodMk
        (contDiff_snd.comp contDiff_fst)).of_le le_top
    have hintegrand : ContDiff ℝ (k : ℕ∞) (fun q : (ℝ × ℝ) × ℝ ↦ q.1.1 * Ψ (q.1.1 * q.2, q.1.2)) :=
      ((contDiff_fst.comp contDiff_fst).of_le le_top).mul ((hΨ_k k hk).comp hcomp_map)
    have hint_k : ContDiff ℝ k (fun p : ℝ × ℝ ↦ ∫ σ in (0 : ℝ)..1, p.1 * Ψ (p.1 * σ, p.2)) :=
      ContDiff.parametric_intervalIntegral hintegrand
    exact (hu₀_d.comp contDiff_snd).add hint_k
  refine ⟨u, hsmooth, fun t ↦ (γ t).property, fun x ↦ ?_, fun t x ↦ hdt (t, x)⟩
  have hγ0 : γ 0 = u₀_c0 := ODE.globalSolution_zero V hV_lip u₀_c0
  dsimp only [u]
  rw [hγ0, hu₀_eq x]

end PeriodicDispersive

end
