/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Distribution.Periodic.Duality

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Fourier.Torus.FourierCoeff

/-!
# Differential Operators and Smooth Multipliers on Periodic Distributions

This module develops continuous linear differential operators, smooth multiplication operators, and
first-order linear partial differential operators on `SmoothTorusFun d T` and on the dual space
`TorusDistribution d T` of periodic distributions.

## Main declarations

* `SmoothTorusFun.lineDerivCLM`, `SmoothTorusFun.partialDeriv`, `SmoothTorusFun.derivOp`:
  directional derivative, coordinate partial derivative, and normalized Fourier-eigenvalue
  derivative operator $D_j = -i \partial_{x_j}$ on `SmoothTorusFun d T`, with Leibniz, exponential,
  symmetry, Fourier-mode, and Fourier-coefficient identities.
* `SmoothTorusFun.mulCLM`, `SmoothTorusFun.compCoordCLM`: continuous pointwise multiplication and
  coordinate pullback continuous linear operators on `SmoothTorusFun d T`.
* `SmoothTorusFun.firstOrderOp`, `SmoothTorusFun.firstOrderOpTranspose`: variable-coefficient
  first-order differential operators $\sum_j c_j D_j + b$ and their formal transposes on
  `SmoothTorusFun d T`.
* `TorusDistribution.derivOp`, `TorusDistribution.mul`, `TorusDistribution.firstOrderOp`:
  distributional extensions via `ContinuousLinearMap.precomp ℂ`, compatibility with
  `TorusDistribution.ofSmooth`, distributional Leibniz and exponential conjugation rules, and
  eigenvalue/regularity invariance lemmas.
* `TorusDistribution.exists_derivOp_eigenmode_two_pi`: concrete Fourier-mode differentiation and
  regular-distribution compatibility witness on `TorusDistribution (Fin 2) (2 * Real.pi)`.

## References

* Maria V. Bartmeyer, Paulo L. Dattori da Silva, Rafael B. Gonzalez, *Global hypoellipticity for
  perturbations of complex vector fields on the torus*, arXiv:2602.21159 (2026) (source licensed
  under CC BY 4.0).
-/

public section

open Complex Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff NNReal Real Topology

noncomputable section

namespace PaperLib

namespace SmoothTorusFun

section Helpers

variable {d : Type*} [Fintype d] {T : ℝ}

private lemma ext_of_lift_eq {f g : SmoothTorusFun d T} (h : f.lift = g.lift) : f = g := by
  ext z
  have hq : Function.Surjective (fun x : d → ℝ ↦ fun i : d ↦ (x i : AddCircle T)) := fun w ↦
    ⟨fun i ↦ (w i).out, funext fun i ↦ by simp⟩
  obtain ⟨x, rfl⟩ := hq z
  simpa only [lift_apply] using congrFun h x

private lemma differentiable_lift (f : SmoothTorusFun d T) : Differentiable ℝ f.lift :=
  f.lift_contDiff.differentiable (by simp)

end Helpers

/-! ### Directional, partial, and Fourier-normalized derivatives on `SmoothTorusFun` -/

section DirectionalDeriv

variable {d : Type*} [Fintype d] {T : ℝ} [hT : Fact (0 < T)]

/-- Directional derivative along `v : d → ℝ` on `SmoothTorusFun d T` as a continuous
`ℂ`-linear operator. -/
def lineDerivCLM (v : d → ℝ) : SmoothTorusFun d T →L[ℂ] SmoothTorusFun d T :=
  let toFun : SmoothTorusFun d T → SmoothTorusFun d T := fun f ↦
    ofPeriodic (fun x ↦ fderiv ℝ f.lift x v)
      (((contDiff_infty_iff_fderiv.1 f.lift_contDiff).2).clm_apply contDiff_const)
      fun x m ↦ by
        have hper : Periodic f.lift (fun i ↦ (m i : ℝ) * T) := fun y ↦ f.lift_periodic y m
        simpa only [add_comm] using congrArg (fun L : (d → ℝ) →L[ℝ] ℂ ↦ L v) (hper.fderiv x)
  let L : SmoothTorusFun d T →ₗ[ℂ] SmoothTorusFun d T :=
    { toFun := toFun
      map_add' := fun f g ↦ by
        refine ext_of_lift_eq <| funext fun x ↦ ?_
        simp only [toFun, lift_ofPeriodic, lift_add]
        rw [fderiv_add (differentiable_lift f x) (differentiable_lift g x)]
        rfl
      map_smul' := fun c f ↦ by
        refine ext_of_lift_eq <| funext fun x ↦ ?_
        simp only [toFun, lift_ofPeriodic, lift_smul, RingHom.id_apply]
        have hf := ((differentiable_lift f x).hasFDerivAt.const_smul c).fderiv
        rw [hf]
        rfl }
  { toLinearMap := L
    cont := continuous_linearMap_of_seminorm_bound L fun k ↦ by
      refine ⟨k + 1, ‖v‖, norm_nonneg v, fun f x ↦ ?_⟩
      change ‖iteratedFDeriv ℝ k (toFun f).lift x‖ ≤ ‖v‖ * seminorm (k + 1) f
      simp only [toFun, lift_ofPeriodic]
      have hf_cd : ContDiffAt ℝ ∞ (fderiv ℝ f.lift) x :=
        ((contDiff_infty_iff_fderiv.1 f.lift_contDiff).2).contDiffAt
      have h1 : ‖iteratedFDeriv ℝ k (fun y ↦ fderiv ℝ f.lift y v) x‖ ≤
          ‖v‖ * ‖iteratedFDeriv ℝ k (fderiv ℝ f.lift) x‖ :=
        norm_iteratedFDeriv_clm_apply_const hf_cd (mod_cast le_top)
      rw [norm_iteratedFDeriv_fderiv] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (norm_iteratedFDeriv_lift_le_seminorm le_rfl f x) (norm_nonneg v)) }

@[simp, grind =]
theorem lift_lineDerivCLM (v : d → ℝ) (f : SmoothTorusFun d T) :
    (lineDerivCLM v f).lift = fun x ↦ fderiv ℝ f.lift x v := by
  have h1 : (lineDerivCLM v f).lift =
      (ofPeriodic (fun x ↦ fderiv ℝ f.lift x v)
        (((contDiff_infty_iff_fderiv.1 f.lift_contDiff).2).clm_apply contDiff_const)
        fun x m ↦ by
          have hper : Periodic f.lift (fun i ↦ (m i : ℝ) * T) := fun y ↦ f.lift_periodic y m
          have hfd := congrArg (fun L : (d → ℝ) →L[ℝ] ℂ ↦ L v) (hper.fderiv x)
          simpa only [add_comm] using hfd).lift :=
    rfl
  rw [h1, lift_ofPeriodic]

theorem lineDerivCLM_apply_lift (v : d → ℝ) (f : SmoothTorusFun d T) (x : d → ℝ) :
    (lineDerivCLM v f).lift x = fderiv ℝ f.lift x v :=
  congrFun (lift_lineDerivCLM v f) x

@[simp]
theorem lineDerivCLM_zero_dir (f : SmoothTorusFun d T) : lineDerivCLM (0 : d → ℝ) f = 0 := by
  refine ext_of_lift_eq <| funext fun x ↦ ?_
  rw [lineDerivCLM_apply_lift, map_zero, lift_zero, Pi.zero_apply]

@[simp]
theorem lineDerivCLM_add_dir (v w : d → ℝ) (f : SmoothTorusFun d T) :
    lineDerivCLM (v + w) f = lineDerivCLM v f + lineDerivCLM w f := by
  refine ext_of_lift_eq <| funext fun x ↦ ?_
  rw [lineDerivCLM_apply_lift, lift_add, Pi.add_apply, lineDerivCLM_apply_lift,
    lineDerivCLM_apply_lift, map_add]

@[simp]
theorem lineDerivCLM_smul_dir (r : ℝ) (v : d → ℝ) (f : SmoothTorusFun d T) :
    lineDerivCLM (r • v) f = (r : ℂ) • lineDerivCLM v f := by
  refine ext_of_lift_eq <| funext fun x ↦ ?_
  rw [lineDerivCLM_apply_lift, lift_smul, Pi.smul_apply, lineDerivCLM_apply_lift, map_smul,
    Complex.real_smul, smul_eq_mul]

@[simp, grind =]
theorem lineDerivCLM_const (v : d → ℝ) (c : ℂ) :
    lineDerivCLM v (const c : SmoothTorusFun d T) = 0 := by
  refine ext_of_lift_eq <| funext fun x ↦ ?_
  rw [lineDerivCLM_apply_lift, lift_const, fderiv_const_apply, zero_apply, lift_zero,
    Pi.zero_apply]

/-- Leibniz product rule for `lineDerivCLM` on `SmoothTorusFun d T`. -/
theorem lineDerivCLM_mul (v : d → ℝ) (f g : SmoothTorusFun d T) :
    lineDerivCLM v (f * g) = lineDerivCLM v f * g + f * lineDerivCLM v g := by
  refine ext_of_lift_eq <| funext fun x ↦ ?_
  have hd :=
    ((differentiable_lift f x).hasFDerivAt.mul (differentiable_lift g x).hasFDerivAt).fderiv
  rw [lineDerivCLM_apply_lift, lift_mul, lift_add, Pi.add_apply, lift_mul, lift_mul,
    Pi.mul_apply, Pi.mul_apply, lineDerivCLM_apply_lift, lineDerivCLM_apply_lift, hd, add_apply,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- Exponential chain rule `lineDerivCLM v f.exp = f.exp * lineDerivCLM v f`. -/
theorem lineDerivCLM_exp (v : d → ℝ) (f : SmoothTorusFun d T) :
    lineDerivCLM v f.exp = f.exp * lineDerivCLM v f := by
  refine ext_of_lift_eq <| funext fun x ↦ ?_
  have hd := ((differentiable_lift f x).hasFDerivAt.cexp).fderiv
  rw [lineDerivCLM_apply_lift, lift_exp, lift_mul, Pi.mul_apply, lift_exp, lineDerivCLM_apply_lift]
  change fderiv ℝ (fun y ↦ cexp (f.lift y)) x v = cexp (f.lift x) * fderiv ℝ f.lift x v
  rw [hd, smul_apply, smul_eq_mul]

private lemma fourierCoeff_eq_unitAddTorus (f : SmoothTorusFun d T) (n : d → ℤ) :
    f.fourierCoeff n =
      _root_.UnitAddTorus.mFourierCoeff (toTauCetiEquiv (toUnitTorusCLE f) : UnitAddTorus d → ℂ)
        n := by
  rw [fourierCoeff_eq_integral, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  let e : (d → AddCircle T) ≃ₜ UnitAddTorus d := Homeomorph.piCongrRight
    (fun _ : d ↦ AddCircle.homeomorphAddCircle T (1 : ℝ) hT.out.ne' one_ne_zero)
  have h1 : MeasureTheory.MeasurePreserving
      (AddCircle.equivAddCircle T (1 : ℝ) hT.out.ne' one_ne_zero)
      (AddCircle.haarAddCircle (T := T)) (AddCircle.haarAddCircle (T := 1)) :=
    (AddCircle.equivAddCircle T (1 : ℝ) hT.out.ne' one_ne_zero).toAddMonoidHom.measurePreserving
      (AddCircle.continuous_equivAddCircle T 1 hT.out.ne' one_ne_zero)
      (AddCircle.equivAddCircle T (1 : ℝ) hT.out.ne' one_ne_zero).surjective
      (by simp)
  have hpi := MeasureTheory.measurePreserving_pi
    (fun _ : d ↦ AddCircle.haarAddCircle (T := T))
    (fun _ : d ↦ AddCircle.haarAddCircle (T := 1))
    (fun _ : d ↦ h1)
  rw [← TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle, ← torusHaarMeasure_def] at hpi
  have hmp : MeasureTheory.MeasurePreserving e.toMeasurableEquiv
      (torusHaarMeasure d T) (MeasureTheory.volume : MeasureTheory.Measure (UnitAddTorus d)) := by
    convert hpi; rfl
  have hint := hmp.integral_comp' fun w : UnitAddTorus d ↦
    _root_.UnitAddTorus.mFourier (-n) w * (toUnitTorusCLE f) w
  simp_rw [smul_eq_mul, toTauCetiEquiv_apply, ← hint]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  change fourierMode (-n) z * f z =
    _root_.UnitAddTorus.mFourier (-n) (e z) * (toUnitTorusCLE f) (e z)
  have hm : _root_.UnitAddTorus.mFourier (-n) (e z) = fourierMode (-n) z := by
    rw [_root_.UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourierMode_apply]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    change AddCircle.fourier ((-n) i) (AddCircle.equivAddCircle T 1 hT.out.ne' one_ne_zero (z i)) =
      AddCircle.fourier ((-n) i) (z i)
    induction z i using QuotientAddGroup.induction_on with
    | H x =>
      rw [AddCircle.equivAddCircle_apply_mk, AddCircle.fourier_coe_apply,
        AddCircle.fourier_coe_apply]
      congr 1
      have hT0 : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT.out.ne'
      push_cast
      field_simp [hT0]
  have hf : (toUnitTorusCLE f) (e z) = f z := by
    rw [toUnitTorusCLE_apply, toUnitTorusEquiv_apply]
    exact congrArg (f : (d → AddCircle T) → ℂ) (funext fun i ↦
      (AddCircle.equivAddCircle T (1 : ℝ) hT.out.ne' one_ne_zero).left_inv (z i))
  rw [hm, hf]

/-- Action of `lineDerivCLM v` on Fourier coefficients. -/
@[simp, grind =]
theorem fourierCoeff_lineDerivCLM (v : d → ℝ) (f : SmoothTorusFun d T) (n : d → ℤ) :
    (lineDerivCLM v f).fourierCoeff n =
      (2 * π * I / (T : ℂ) * ∑ i : d, (n i : ℂ) * (v i : ℂ)) * f.fourierCoeff n := by
  let g : UnitAddTorus d → ℂ := (toTauCetiEquiv (toUnitTorusCLE f) : UnitAddTorus d → ℂ)
  have hg_mem : g ∈ TauCeti.UnitAddTorus.smoothFunctions d :=
    (toTauCetiEquiv (toUnitTorusCLE f)).property
  have hg_diff : ∀ x : d → ℝ,
      DifferentiableAt ℝ (fun y : d → ℝ ↦ g fun i ↦ (y i : UnitAddCircle)) x := fun x ↦
    ((TauCeti.UnitAddTorus.mem_smoothFunctions.1 hg_mem).differentiable (by simp)) x
  have hg_eq : (fun y : d → ℝ ↦ g fun i ↦ (y i : UnitAddCircle)) =
      f.lift ∘ (T • ContinuousLinearMap.id ℝ (d → ℝ)) := by
    funext y
    simpa only [g, toTauCetiEquiv_apply, toUnitTorusCLE_apply, Function.comp_apply,
      smul_apply, ContinuousLinearMap.id_apply, lift_apply] using
      lift_toUnitTorusEquiv f y
  have hderiv_g (x : d → ℝ) :
      _root_.UnitAddTorus.lineDeriv g v (fun i ↦ (x i : UnitAddCircle)) =
        (T : ℂ) * (lineDerivCLM v f).lift (T • x) := by
    rw [_root_.UnitAddTorus.lineDeriv_coe x v (hg_diff x), lineDerivCLM_apply_lift]
    have hcomp :
        HasFDerivAt (f.lift ∘ (T • ContinuousLinearMap.id ℝ (d → ℝ)))
          ((fderiv ℝ f.lift (T • x)).comp (T • ContinuousLinearMap.id ℝ (d → ℝ))) x :=
      (differentiable_lift f (T • x)).hasFDerivAt.comp x
        (T • ContinuousLinearMap.id ℝ (d → ℝ)).hasFDerivAt
    rw [hg_eq, hcomp.fderiv, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_smul, Complex.real_smul]
  have hfun : (toTauCetiEquiv (toUnitTorusCLE (lineDerivCLM v f)) : UnitAddTorus d → ℂ) =
      ((T : ℂ)⁻¹) • _root_.UnitAddTorus.lineDeriv g v := by
    ext z
    have hq : Function.Surjective (fun x : d → ℝ ↦ fun i : d ↦ (x i : UnitAddCircle)) :=
      fun w ↦ ⟨fun i ↦ (w i).out, funext fun i ↦ by simp⟩
    obtain ⟨x, rfl⟩ := hq z
    have h1 : (toTauCetiEquiv (toUnitTorusCLE (lineDerivCLM v f)) : UnitAddTorus d → ℂ)
        (fun i ↦ (x i : UnitAddCircle)) = (lineDerivCLM v f).lift (T • x) := by
      simpa only [toTauCetiEquiv_apply, toUnitTorusCLE_apply, lift_apply] using
        lift_toUnitTorusEquiv (lineDerivCLM v f) x
    rw [h1, Pi.smul_apply, smul_eq_mul, hderiv_g x, ← mul_assoc,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hT.out.ne'), one_mul]
  have hg_c1 : ContDiff ℝ 1 (fun x : d → ℝ ↦ g fun i ↦ (x i : UnitAddCircle)) :=
    (TauCeti.UnitAddTorus.mem_smoothFunctions.1 hg_mem).of_le (by simp)
  rw [fourierCoeff_eq_unitAddTorus, hfun, _root_.UnitAddTorus.mFourierCoeff_smul,
    _root_.UnitAddTorus.mFourierCoeff_lineDeriv hg_c1 v n, ← fourierCoeff_eq_unitAddTorus,
    smul_eq_mul]
  ring

/-- `lineDerivCLM v` acts diagonally on each Fourier exponential mode `fourierMode n`. -/
@[simp, grind =]
theorem lineDerivCLM_fourierMode (v : d → ℝ) (n : d → ℤ) :
    lineDerivCLM v (fourierMode n : SmoothTorusFun d T) =
      (2 * π * I / (T : ℂ) * ∑ i : d, (n i : ℂ) * (v i : ℂ)) •
        (fourierMode n : SmoothTorusFun d T) := by
  classical
  refine eq_of_fourierCoeff_eq fun m ↦ ?_
  rw [fourierCoeff_lineDerivCLM, fourierCoeff_smul, fourierCoeff_fourierMode]
  by_cases h : n = m
  · subst h; simp
  · simp [h]

/-- Directional derivatives commute on `SmoothTorusFun d T`. -/
theorem lineDerivCLM_comm (v w : d → ℝ) (f : SmoothTorusFun d T) :
    lineDerivCLM v (lineDerivCLM w f) = lineDerivCLM w (lineDerivCLM v f) := by
  refine eq_of_fourierCoeff_eq fun n ↦ ?_
  simp only [fourierCoeff_lineDerivCLM]
  ring

/-- The `j`-th coordinate partial derivative $\partial_{x_j}$ on `SmoothTorusFun d T`. -/
def partialDeriv [DecidableEq d] (j : d) : SmoothTorusFun d T →L[ℂ] SmoothTorusFun d T :=
  lineDerivCLM (Pi.single j 1)

section PartialDeriv

variable [DecidableEq d]

/-- Definitional unfolding of `SmoothTorusFun.partialDeriv`. -/
theorem partialDeriv_def (j : d) :
    (partialDeriv (d := d) (T := T) j) = lineDerivCLM (Pi.single j 1) := by
  rfl

@[simp, grind =]
theorem partialDeriv_apply (j : d) (f : SmoothTorusFun d T) :
    partialDeriv j f = lineDerivCLM (Pi.single j 1) f := by
  rfl

theorem partialDeriv_const (j : d) (c : ℂ) :
    partialDeriv j (const c : SmoothTorusFun d T) = 0 :=
  lineDerivCLM_const _ c

/-- Leibniz product rule for `SmoothTorusFun.partialDeriv`. -/
theorem partialDeriv_mul (j : d) (f g : SmoothTorusFun d T) :
    partialDeriv j (f * g) = partialDeriv j f * g + f * partialDeriv j g :=
  lineDerivCLM_mul _ f g

/-- Exponential chain rule for `SmoothTorusFun.partialDeriv`. -/
theorem partialDeriv_exp (j : d) (f : SmoothTorusFun d T) :
    partialDeriv j f.exp = f.exp * partialDeriv j f :=
  lineDerivCLM_exp _ f

theorem fourierCoeff_partialDeriv (j : d) (f : SmoothTorusFun d T) (n : d → ℤ) :
    (partialDeriv j f).fourierCoeff n = (2 * π * I / (T : ℂ) * (n j : ℂ)) * f.fourierCoeff n := by
  rw [partialDeriv_apply, fourierCoeff_lineDerivCLM]
  simp only [Pi.single_apply, apply_ite, Complex.ofReal_one, Complex.ofReal_zero, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem partialDeriv_fourierMode (j : d) (n : d → ℤ) :
    partialDeriv j (fourierMode n : SmoothTorusFun d T) =
      (2 * π * I / (T : ℂ) * (n j : ℂ)) • (fourierMode n : SmoothTorusFun d T) := by
  rw [partialDeriv_apply, lineDerivCLM_fourierMode]
  simp only [Pi.single_apply, apply_ite, Complex.ofReal_one, Complex.ofReal_zero, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Coordinate partial derivatives commute on `SmoothTorusFun d T`. -/
theorem partialDeriv_comm (i j : d) (f : SmoothTorusFun d T) :
    partialDeriv i (partialDeriv j f) = partialDeriv j (partialDeriv i f) :=
  lineDerivCLM_comm _ _ f

/-- The normalized Fourier-multiplier partial derivative $D_j = -i \partial_{x_j}$ on
`SmoothTorusFun d T`. On period $T = 2\pi$, $D_j(e_n) = n_j e_n$. -/
def derivOp (j : d) : SmoothTorusFun d T →L[ℂ] SmoothTorusFun d T :=
  (-Complex.I) • partialDeriv j

/-- Definitional unfolding of `SmoothTorusFun.derivOp`. -/
theorem derivOp_def (j : d) :
    (derivOp (d := d) (T := T) j) = (-Complex.I) • partialDeriv j := by
  rfl

@[simp, grind =]
theorem derivOp_apply (j : d) (f : SmoothTorusFun d T) :
    derivOp j f = (-Complex.I) • partialDeriv j f := by
  rfl

theorem derivOp_const (j : d) (c : ℂ) :
    derivOp j (const c : SmoothTorusFun d T) = 0 := by
  simp [derivOp_apply]

/-- Leibniz product rule for $D_j = -i \partial_{x_j}$ on `SmoothTorusFun d T`. -/
theorem derivOp_mul (j : d) (f g : SmoothTorusFun d T) :
    derivOp j (f * g) = derivOp j f * g + f * derivOp j g := by
  simp only [derivOp_apply, partialDeriv_mul, smul_add, smul_mul_assoc, mul_smul_comm]

/-- Exponential chain rule `derivOp j f.exp = f.exp * derivOp j f`. -/
theorem derivOp_exp (j : d) (f : SmoothTorusFun d T) :
    derivOp j f.exp = f.exp * derivOp j f := by
  simp only [derivOp_apply, partialDeriv_exp, mul_smul_comm]

theorem fourierCoeff_derivOp (j : d) (f : SmoothTorusFun d T) (n : d → ℤ) :
    (derivOp j f).fourierCoeff n = (2 * π / (T : ℂ) * (n j : ℂ)) * f.fourierCoeff n := by
  rw [derivOp_apply, fourierCoeff_smul, fourierCoeff_partialDeriv]
  calc (-I) * (2 * π * I / (T : ℂ) * (n j : ℂ) * f.fourierCoeff n)
      = (- (I * I)) * (2 * π / (T : ℂ) * (n j : ℂ) * f.fourierCoeff n) := by ring
    _ = (2 * π / (T : ℂ) * (n j : ℂ)) * f.fourierCoeff n := by rw [Complex.I_mul_I]; ring

theorem derivOp_fourierMode (j : d) (n : d → ℤ) :
    derivOp j (fourierMode n : SmoothTorusFun d T) =
      (2 * π / (T : ℂ) * (n j : ℂ)) • (fourierMode n : SmoothTorusFun d T) := by
  rw [derivOp_apply, partialDeriv_fourierMode, smul_smul]
  congr 1
  calc (-I) * (2 * π * I / (T : ℂ) * (n j : ℂ))
      = (- (I * I)) * (2 * π / (T : ℂ) * (n j : ℂ)) := by ring
    _ = 2 * π / (T : ℂ) * (n j : ℂ) := by rw [Complex.I_mul_I]; ring

section TwoPi

local instance instFactTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- On period $T = 2\pi$, `derivOp j` multiplies the $n$-th Fourier coefficient by $n_j$. -/
theorem fourierCoeff_derivOp_two_pi (j : d) (f : SmoothTorusFun d (2 * π)) (n : d → ℤ) :
    (derivOp j f).fourierCoeff n = (n j : ℂ) * f.fourierCoeff n := by
  rw [fourierCoeff_derivOp]
  have hpi : ((2 * π : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.two_pi_pos.ne'
  push_cast
  field_simp [hpi]

/-- On period $T = 2\pi$, `fourierMode n` is an eigenvector of `derivOp j` with eigenvalue
`n j`. -/
theorem derivOp_fourierMode_two_pi (j : d) (n : d → ℤ) :
    derivOp j (fourierMode n : SmoothTorusFun d (2 * π)) =
      (n j : ℂ) • (fourierMode n : SmoothTorusFun d (2 * π)) := by
  rw [derivOp_fourierMode]
  have hpi : ((2 * π : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.two_pi_pos.ne'
  congr 1
  push_cast
  field_simp [hpi]

end TwoPi

/-- The operators `derivOp i` and `derivOp j` commute on `SmoothTorusFun d T`. -/
theorem derivOp_comm (i j : d) (f : SmoothTorusFun d T) :
    derivOp i (derivOp j f) = derivOp j (derivOp i f) := by
  simp only [derivOp_apply, map_smul, partialDeriv_comm]

end PartialDeriv

end DirectionalDeriv

/-! ### Smooth multiplication and coordinate pullback operators -/

section MultiplicationAndPullback

variable {d : Type*} [Fintype d] {T : ℝ} [hT : Fact (0 < T)]

/-- Continuous `ℂ`-linear operator of pointwise multiplication by `a : SmoothTorusFun d T`. -/
def mulCLM (a : SmoothTorusFun d T) : SmoothTorusFun d T →L[ℂ] SmoothTorusFun d T :=
  let L : SmoothTorusFun d T →ₗ[ℂ] SmoothTorusFun d T :=
    { toFun := fun f ↦ a * f
      map_add' := fun f g ↦ mul_add a f g
      map_smul' := fun c f ↦ by simp only [RingHom.id_apply, mul_smul_comm] }
  { toLinearMap := L
    cont := continuous_linearMap_of_seminorm_bound L fun k ↦ by
      refine ⟨k, 2 ^ k * seminorm k a, by positivity, fun f x ↦ ?_⟩
      change ‖iteratedFDeriv ℝ k (a * f).lift x‖ ≤ 2 ^ k * seminorm k a * seminorm k f
      rw [lift_mul]
      have hmul : ‖iteratedFDeriv ℝ k (fun y ↦ a.lift y * f.lift y) x‖ ≤
          ∑ i ∈ Finset.range (k + 1),
            (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i a.lift x‖ *
              ‖iteratedFDeriv ℝ (k - i) f.lift x‖ :=
        norm_iteratedFDeriv_mul_le (N := ∞) a.lift_contDiff f.lift_contDiff x (mod_cast le_top)
      refine hmul.trans ?_
      have hterm : ∀ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i a.lift x‖ *
            ‖iteratedFDeriv ℝ (k - i) f.lift x‖ ≤
          (k.choose i : ℝ) * (seminorm k a * seminorm k f) := fun i hi ↦ by
        have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (norm_iteratedFDeriv_lift_le_seminorm hik a x)
            (norm_iteratedFDeriv_lift_le_seminorm (Nat.sub_le k i) f x)
            (norm_nonneg _) (apply_nonneg _ _))
          (Nat.cast_nonneg _)
      calc ∑ i ∈ Finset.range (k + 1),
              (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i a.lift x‖ *
                ‖iteratedFDeriv ℝ (k - i) f.lift x‖
          ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (seminorm k a * seminorm k f) :=
            Finset.sum_le_sum hterm
        _ = (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) * (seminorm k a * seminorm k f) := by
            rw [← Finset.sum_mul]
        _ = 2 ^ k * seminorm k a * seminorm k f := by
            norm_cast
            rw [Nat.sum_range_choose, mul_assoc] }

@[simp, grind =]
theorem mulCLM_apply (a f : SmoothTorusFun d T) : mulCLM a f = a * f  := by rfl

@[simp] theorem mulCLM_zero : (mulCLM (0 : SmoothTorusFun d T)) = 0 := by ext f z; simp

@[simp] theorem mulCLM_one : (mulCLM (1 : SmoothTorusFun d T)) = ContinuousLinearMap.id ℂ _ := by
  ext f z; simp

theorem mulCLM_const (c : ℂ) (f : SmoothTorusFun d T) :
    mulCLM (const c) f = c • f := by
  ext z; simp [Algebra.smul_def]

theorem mulCLM_mul (a b f : SmoothTorusFun d T) :
    mulCLM (a * b) f = mulCLM a (mulCLM b f) := by
  ext z; simp [mul_assoc]

theorem mulCLM_comm (a b f : SmoothTorusFun d T) :
    mulCLM a (mulCLM b f) = mulCLM b (mulCLM a f) := by
  ext z; simp [mul_left_comm]

/-- Continuous `ℂ`-linear pullback `f ↦ (z ↦ f (z ∘ ι))` along an index map `ι : d₂ → d₁`. -/
def compCoordCLM {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] (ι : d₂ → d₁) :
    SmoothTorusFun d₂ T →L[ℂ] SmoothTorusFun d₁ T :=
  let projMap : (d₁ → ℝ) →L[ℝ] (d₂ → ℝ) :=
    ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.proj (ι j)
  let L : SmoothTorusFun d₂ T →ₗ[ℂ] SmoothTorusFun d₁ T :=
    { toFun := fun f ↦
        { toFun := fun z ↦ f (fun j ↦ z (ι j))
          contDiff_lift' := f.lift_contDiff.comp projMap.contDiff }
      map_add' := fun _ _ ↦ ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ ext fun _ ↦ rfl }
  { toLinearMap := L
    cont := continuous_linearMap_of_seminorm_bound L fun k ↦ by
      refine ⟨k, 1, zero_le_one, fun f x ↦ ?_⟩
      change ‖iteratedFDeriv ℝ k (f.lift ∘ projMap) x‖ ≤ 1 * seminorm k f
      have hproj : ‖projMap‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
        rw [one_mul]
        exact (pi_norm_le_iff_of_nonneg (norm_nonneg y)).2 fun j ↦ norm_le_pi_norm y (ι j)
      rw [one_mul, projMap.iteratedFDeriv_comp_right
        (f.lift_contDiff.of_le (mod_cast le_top)) x le_rfl]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      calc ‖iteratedFDeriv ℝ k f.lift (projMap x)‖ * ‖projMap‖ ^ k
          ≤ ‖iteratedFDeriv ℝ k f.lift (projMap x)‖ * 1 ^ k := by gcongr
        _ ≤ seminorm k f := by
            rw [one_pow, mul_one]
            exact norm_iteratedFDeriv_lift_le_seminorm le_rfl f _ }

@[simp, grind =]
theorem compCoordCLM_apply {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] (ι : d₂ → d₁)
    (f : SmoothTorusFun d₂ T) (z : d₁ → AddCircle T) :
    compCoordCLM (T := T) ι f z = f (fun j ↦ z (ι j)) := by
  rfl

@[simp, grind =]
theorem lift_compCoordCLM {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] (ι : d₂ → d₁)
    (f : SmoothTorusFun d₂ T) :
    (compCoordCLM (T := T) ι f).lift = fun x ↦ f.lift (x ∘ ι) := by
  rfl

@[simp]
theorem compCoordCLM_const {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] (ι : d₂ → d₁) (c : ℂ) :
    compCoordCLM (T := T) ι (const c) = const c :=
  ext fun _ ↦ rfl

@[simp]
theorem compCoordCLM_mul {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] (ι : d₂ → d₁)
    (f g : SmoothTorusFun d₂ T) :
    compCoordCLM (T := T) ι (f * g) = compCoordCLM ι f * compCoordCLM ι g :=
  ext fun _ ↦ rfl

@[simp]
theorem compCoordCLM_exp {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] (ι : d₂ → d₁)
    (f : SmoothTorusFun d₂ T) :
    compCoordCLM (T := T) ι f.exp = (compCoordCLM ι f).exp :=
  ext fun _ ↦ by simp [compCoordCLM_apply, exp_apply]

/-- Chain rule for directional derivatives of a coordinate pullback `compCoordCLM ι f`. -/
theorem lineDerivCLM_compCoordCLM {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] (ι : d₂ → d₁)
    (v : d₁ → ℝ) (f : SmoothTorusFun d₂ T) :
    lineDerivCLM v (compCoordCLM (T := T) ι f) = compCoordCLM ι (lineDerivCLM (v ∘ ι) f) := by
  refine ext_of_lift_eq <| funext fun x ↦ ?_
  rw [lineDerivCLM_apply_lift, lift_compCoordCLM, lift_compCoordCLM]
  dsimp only
  rw [lineDerivCLM_apply_lift]
  let projMap : (d₁ → ℝ) →L[ℝ] (d₂ → ℝ) :=
    ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.proj (ι j)
  have hcomp :
      HasFDerivAt (f.lift ∘ projMap)
        ((fderiv ℝ f.lift (projMap x)).comp projMap) x :=
    (differentiable_lift f (projMap x)).hasFDerivAt.comp x projMap.hasFDerivAt
  change fderiv ℝ (f.lift ∘ projMap) x v = fderiv ℝ f.lift (x ∘ ι) (v ∘ ι)
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  rfl

/-- Coordinate derivatives annihilate pullbacks along maps missing coordinate `i`. -/
theorem derivOp_compCoordCLM_eq_zero {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁]
    (ι : d₂ → d₁) {i : d₁} (hi : ∀ j : d₂, ι j ≠ i) (f : SmoothTorusFun d₂ T) :
    derivOp i (compCoordCLM (T := T) ι f) = 0 := by
  have hzero : (Pi.single i (1 : ℝ) : d₁ → ℝ) ∘ ι = 0 := funext fun j ↦
    Pi.single_eq_of_ne (hi j) _
  rw [derivOp_apply, partialDeriv_apply, lineDerivCLM_compCoordCLM, hzero, lineDerivCLM_zero_dir,
    map_zero, smul_zero]

end MultiplicationAndPullback

/-! ### Variable-coefficient first-order differential operators -/

section FirstOrderOp

variable {d : Type*} [Fintype d] [DecidableEq d] {T : ℝ} [Fact (0 < T)]

/-- First-order linear partial differential operator $P = \sum_{j \in d} c_j D_j + b$ on
`SmoothTorusFun d T`. -/
def firstOrderOp (c : d → SmoothTorusFun d T) (b : SmoothTorusFun d T) :
    SmoothTorusFun d T →L[ℂ] SmoothTorusFun d T :=
  (∑ j : d, (mulCLM (c j)).comp (derivOp j)) + mulCLM b

/-- Formal transpose $P^\top \varphi = -\sum_{j \in d} D_j(c_j \varphi) + b \varphi$ of
`firstOrderOp c b` on `SmoothTorusFun d T`. -/
def firstOrderOpTranspose (c : d → SmoothTorusFun d T) (b : SmoothTorusFun d T) :
    SmoothTorusFun d T →L[ℂ] SmoothTorusFun d T :=
  (∑ j : d, -(derivOp j).comp (mulCLM (c j))) + mulCLM b

@[simp, grind =]
theorem firstOrderOp_apply (c : d → SmoothTorusFun d T) (b f : SmoothTorusFun d T) :
    firstOrderOp c b f = (∑ j : d, c j * derivOp j f) + b * f := by
  simp [firstOrderOp]

@[simp, grind =]
theorem firstOrderOpTranspose_apply (c : d → SmoothTorusFun d T) (b φ : SmoothTorusFun d T) :
    firstOrderOpTranspose c b φ = (∑ j : d, -derivOp j (c j * φ)) + b * φ := by
  simp [firstOrderOpTranspose]

/-- Exponential conjugation identity for `firstOrderOp`:
`(∑ c_j D_j + b)(e^g f) = e^g ((∑ c_j D_j + (b + ∑ c_j D_j g)) f)`. -/
theorem firstOrderOp_mul_exp (c : d → SmoothTorusFun d T) (b g f : SmoothTorusFun d T) :
    firstOrderOp c b (g.exp * f) =
      g.exp * firstOrderOp c (b + ∑ j : d, c j * derivOp j g) f := by
  simp only [firstOrderOp_apply, derivOp_mul, derivOp_exp, mul_add, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  have h1 : ∀ j : d, c j * (g.exp * derivOp j g * f) = g.exp * (c j * derivOp j g * f) :=
    fun j ↦ by ring
  have h2 : ∀ j : d, c j * (g.exp * derivOp j f) = g.exp * (c j * derivOp j f) :=
    fun j ↦ by ring
  simp_rw [h1, h2]
  have hb : b * (g.exp * f) = g.exp * (b * f) := by ring
  rw [hb]
  abel

section FirstOrderOpTwoPi

local instance instFactTwoPiPosFirstOrder : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- Constant-coefficient first-order operator acting on a Fourier mode on period `2 * π`. -/
theorem firstOrderOp_const_fourierMode_two_pi (α : d → ℂ) (μ : ℂ) (n : d → ℤ) :
    firstOrderOp (T := 2 * π) (fun j ↦ const (α j)) (const μ) (fourierMode n) =
      ((∑ j : d, α j * (n j : ℂ)) + μ) • (fourierMode n : SmoothTorusFun d (2 * π)) := by
  ext z
  simp only [firstOrderOp_apply, const_apply, derivOp_fourierMode_two_pi, smul_apply, smul_eq_mul,
    add_apply, sum_apply, mul_apply, Finset.sum_mul, add_mul]
  refine congrArg (· + μ * fourierMode n z) (Finset.sum_congr rfl fun j _ ↦ by ring)

end FirstOrderOpTwoPi

end FirstOrderOp

end SmoothTorusFun

namespace TorusDistribution

section Operations

variable {d : Type*} [Fintype d] {T : ℝ} [Fact (0 < T)]

/-- Smooth multiplication operator $u \mapsto a u$ on periodic distributions, defined by
$(a u)(\varphi) = u(a \varphi)$. -/
def mul (a : SmoothTorusFun d T) : TorusDistribution d T →L[ℂ] TorusDistribution d T :=
  (SmoothTorusFun.mulCLM a).precomp ℂ

@[simp, grind =]
theorem mul_apply (a : SmoothTorusFun d T) (u : TorusDistribution d T) (φ : SmoothTorusFun d T) :
    mul a u φ = u (a * φ) := by
  rfl

@[simp]
theorem mul_zero (u : TorusDistribution d T) : mul (0 : SmoothTorusFun d T) u = 0 := by
  ext φ; simp

@[simp]
theorem mul_one (u : TorusDistribution d T) : mul (1 : SmoothTorusFun d T) u = u := by
  ext φ; simp

@[simp, grind =]
theorem mul_const (c : ℂ) (u : TorusDistribution d T) :
    mul (SmoothTorusFun.const c) u = c • u := by
  ext φ
  have h : SmoothTorusFun.const c * φ = c • φ := by ext z; simp
  simp [h]

/-- Associativity of smooth multiplication on periodic distributions. -/
theorem mul_mul (a b : SmoothTorusFun d T) (u : TorusDistribution d T) :
    mul (a * b) u = mul a (mul b u) := by
  ext φ
  simp only [mul_apply]
  exact congrArg u (by ring)

/-- Commutativity of smooth multiplication on periodic distributions. -/
theorem mul_comm_left (a b : SmoothTorusFun d T) (u : TorusDistribution d T) :
    mul a (mul b u) = mul b (mul a u) := by
  ext φ
  simp only [mul_apply]
  exact congrArg u (mul_left_comm b a φ)

/-- Compatibility of `TorusDistribution.mul` with the regular embedding `ofSmooth`. -/
@[simp, grind =]
theorem mul_ofSmooth (a f : SmoothTorusFun d T) :
    mul a (ofSmooth f) = ofSmooth (a * f) := by
  ext φ
  simp only [mul_apply, ofSmooth_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  change f z * (a z * φ z) = (a z * f z) * φ z
  ring

/-- Regularity invariance under multiplication by a nowhere-vanishing smooth unit `a * b = 1`. -/
theorem mem_range_ofSmooth_mul_iff_of_mul_eq_one {a b : SmoothTorusFun d T} (hab : a * b = 1)
    (u : TorusDistribution d T) :
    mul a u ∈ Set.range (ofSmooth (d := d) (T := T)) ↔
      u ∈ Set.range (ofSmooth (d := d) (T := T)) := by
  have hba : b * a = 1 := by rw [mul_comm]; exact hab
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨b * f, ?_⟩
    calc ofSmooth (b * f) = mul b (ofSmooth f) := (mul_ofSmooth b f).symm
      _ = mul b (mul a u) := by rw [hf]
      _ = mul (b * a) u := (mul_mul b a u).symm
      _ = u := by rw [hba, mul_one]
  · rintro ⟨f, rfl⟩
    exact ⟨a * f, (mul_ofSmooth a f).symm⟩

/-- Regularity invariance under multiplication by a smooth complex exponential `g.exp`. -/
theorem mem_range_ofSmooth_mul_exp_iff (g : SmoothTorusFun d T) (u : TorusDistribution d T) :
    mul g.exp u ∈ Set.range (ofSmooth (d := d) (T := T)) ↔
      u ∈ Set.range (ofSmooth (d := d) (T := T)) :=
  mem_range_ofSmooth_mul_iff_of_mul_eq_one
    (by rw [← SmoothTorusFun.exp_add, add_neg_cancel, SmoothTorusFun.exp_zero]) u

/-- Distributional left linearity of `mul`: `(a + b) u = a u + b u`. -/
theorem mul_add_left (a b : SmoothTorusFun d T) (u : TorusDistribution d T) :
    mul (a + b) u = mul a u + mul b u := by
  ext φ; simp [add_mul]

/-- Distributional finite-sum linearity of `mul`. -/
theorem mul_sum_left {ι : Type*} (s : Finset ι) (a : ι → SmoothTorusFun d T)
    (u : TorusDistribution d T) :
    mul (∑ i ∈ s, a i) u = ∑ i ∈ s, mul (a i) u := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, mul_add_left, ih]

private lemma fourierCoeff_sum {ι : Type*} (s : Finset ι) (F : ι → TorusDistribution d T)
    (n : d → ℤ) :
    (∑ i ∈ s, F i).fourierCoeff n = ∑ i ∈ s, (F i).fourierCoeff n := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, fourierCoeff_add, ih]

section DerivOp

variable [DecidableEq d]

/-- Normalized distributional coordinate derivative $D_j u$ defined by duality
$(D_j u)(\varphi) = - u(D_j \varphi)$. -/
def derivOp (j : d) : TorusDistribution d T →L[ℂ] TorusDistribution d T :=
  -((SmoothTorusFun.derivOp j).precomp ℂ)

@[simp, grind =]
theorem derivOp_apply (j : d) (u : TorusDistribution d T) (φ : SmoothTorusFun d T) :
    derivOp j u φ = -u (SmoothTorusFun.derivOp j φ) := by
  rfl

@[simp, grind =]
theorem fourierCoeff_derivOp (j : d) (u : TorusDistribution d T) (n : d → ℤ) :
    (derivOp j u).fourierCoeff n = (2 * π / (T : ℂ) * (n j : ℂ)) * u.fourierCoeff n := by
  rw [fourierCoeff_def, derivOp_apply, SmoothTorusFun.derivOp_fourierMode, map_smul, smul_eq_mul,
    ← fourierCoeff_def]
  simp only [Pi.neg_apply, Int.cast_neg]
  ring

local instance instFactTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

theorem fourierCoeff_derivOp_two_pi (j : d) (u : TorusDistribution d (2 * π)) (n : d → ℤ) :
    (derivOp j u).fourierCoeff n = (n j : ℂ) * u.fourierCoeff n := by
  rw [fourierCoeff_derivOp]
  have hpi : ((2 * π : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.two_pi_pos.ne'
  push_cast
  field_simp [hpi]

/-- Distributional derivative `TorusDistribution.derivOp` extends `SmoothTorusFun.derivOp` on
regular distributions. -/
@[simp, grind =]
theorem derivOp_ofSmooth (j : d) (f : SmoothTorusFun d T) :
    derivOp j (ofSmooth f) = ofSmooth (SmoothTorusFun.derivOp j f) :=
  ext_fourierCoeff fun n ↦ by
    rw [fourierCoeff_derivOp, fourierCoeff_ofSmooth, fourierCoeff_ofSmooth,
      SmoothTorusFun.fourierCoeff_derivOp]

/-- Distributional coordinate derivatives commute. -/
theorem derivOp_comm (i j : d) (u : TorusDistribution d T) :
    derivOp i (derivOp j u) = derivOp j (derivOp i u) :=
  ext_fourierCoeff fun n ↦ by simp only [fourierCoeff_derivOp]; ring

/-- Distributional Leibniz product rule `derivOp j (mul a u)`. -/
theorem derivOp_mul (j : d) (a : SmoothTorusFun d T) (u : TorusDistribution d T) :
    derivOp j (mul a u) = mul (SmoothTorusFun.derivOp j a) u + mul a (derivOp j u) := by
  ext φ
  simp only [derivOp_apply, mul_apply, add_apply, SmoothTorusFun.derivOp_mul, map_add,
    neg_add_rev]
  ring

/-- Distributional first-order linear differential operator $P = \sum_{j \in d} c_j D_j + b$,
defined as the transpose of `SmoothTorusFun.firstOrderOpTranspose c b`. -/
def firstOrderOp (c : d → SmoothTorusFun d T) (b : SmoothTorusFun d T) :
    TorusDistribution d T →L[ℂ] TorusDistribution d T :=
  (SmoothTorusFun.firstOrderOpTranspose c b).precomp ℂ

@[simp, grind =]
theorem firstOrderOp_apply (c : d → SmoothTorusFun d T) (b : SmoothTorusFun d T)
    (u : TorusDistribution d T) (φ : SmoothTorusFun d T) :
    firstOrderOp c b u φ = u (SmoothTorusFun.firstOrderOpTranspose c b φ) := by
  rfl

/-- Decomposition of `TorusDistribution.firstOrderOp` into smooth multiplications and distributional
derivatives. -/
theorem firstOrderOp_eq (c : d → SmoothTorusFun d T) (b : SmoothTorusFun d T) :
    firstOrderOp c b = (∑ j : d, (mul (c j)).comp (derivOp j)) + mul b := by
  ext u φ
  simp only [firstOrderOp_apply, SmoothTorusFun.firstOrderOpTranspose_apply, add_apply, sum_apply,
    ContinuousLinearMap.comp_apply, map_add, map_sum, map_neg, mul_apply, derivOp_apply]

/-- Compatibility of `TorusDistribution.firstOrderOp` with `ofSmooth`. -/
@[simp, grind =]
theorem firstOrderOp_ofSmooth (c : d → SmoothTorusFun d T) (b f : SmoothTorusFun d T) :
    firstOrderOp c b (ofSmooth f) = ofSmooth (SmoothTorusFun.firstOrderOp c b f) := by
  rw [firstOrderOp_eq]
  simp only [add_apply, sum_apply, ContinuousLinearMap.comp_apply, derivOp_ofSmooth, mul_ofSmooth,
    ← map_sum, ← map_add, SmoothTorusFun.firstOrderOp_apply]

/-- Distributional exponential conjugation identity:
`firstOrderOp c b (mul g.exp u) = mul g.exp (firstOrderOp c (b + ∑ j, c j * derivOp j g) u)`. -/
theorem firstOrderOp_mul_exp (c : d → SmoothTorusFun d T) (b g : SmoothTorusFun d T)
    (u : TorusDistribution d T) :
    firstOrderOp c b (mul g.exp u) =
      mul g.exp (firstOrderOp c (b + ∑ j : d, c j * SmoothTorusFun.derivOp j g) u) := by
  rw [firstOrderOp_eq, firstOrderOp_eq]
  simp only [add_apply, sum_apply, ContinuousLinearMap.comp_apply, derivOp_mul,
    SmoothTorusFun.derivOp_exp, map_add, map_sum, ← mul_mul, mul_add_left, mul_sum_left,
    Finset.sum_add_distrib]
  have h1 : ∀ j : d, c j * (g.exp * SmoothTorusFun.derivOp j g) =
      g.exp * (c j * SmoothTorusFun.derivOp j g) := fun j ↦ by ring
  have h2 : ∀ j : d, c j * g.exp = g.exp * c j := fun j ↦ mul_comm _ _
  have hb : mul b (mul g.exp u) = mul g.exp (mul b u) := mul_comm_left b g.exp u
  simp_rw [h1, h2, mul_mul, hb]
  abel

/-- Fourier coefficients of a constant-coefficient first-order operator `firstOrderOp` on
`TorusDistribution d T`. -/
theorem fourierCoeff_firstOrderOp_const (α : d → ℂ) (μ : ℂ) (u : TorusDistribution d T)
    (n : d → ℤ) :
    (firstOrderOp (fun j ↦ SmoothTorusFun.const (α j)) (SmoothTorusFun.const μ) u).fourierCoeff
        n =
      ((∑ j : d, α j * (2 * π / (T : ℂ) * (n j : ℂ))) + μ) * u.fourierCoeff n := by
  rw [firstOrderOp_eq]
  simp only [add_apply, sum_apply, ContinuousLinearMap.comp_apply, fourierCoeff_add,
    fourierCoeff_sum, mul_const, fourierCoeff_smul, fourierCoeff_derivOp, Finset.sum_mul, add_mul]
  refine congrArg (· + μ * u.fourierCoeff n) (Finset.sum_congr rfl fun j _ ↦ by ring)

/-- On period `T = 2 * π`, a constant-coefficient first-order operator acts as a Fourier
multiplier by `(∑ j, α j * n j) + μ`. -/
theorem fourierCoeff_firstOrderOp_const_two_pi (α : d → ℂ) (μ : ℂ)
    (u : TorusDistribution d (2 * π)) (n : d → ℤ) :
    (firstOrderOp (T := 2 * π) (fun j ↦ SmoothTorusFun.const (α j)) (SmoothTorusFun.const μ)
        u).fourierCoeff n =
      ((∑ j : d, α j * (n j : ℂ)) + μ) * u.fourierCoeff n := by
  rw [fourierCoeff_firstOrderOp_const]
  have hpi : ((2 * π : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.two_pi_pos.ne'
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  push_cast
  field_simp [hpi]

end DerivOp

section Witnesses

local instance instFactTwoPiPosWitness : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- Concrete positive and negative Fourier-mode differentiation witness on
`TorusDistribution (Fin 2) (2 * Real.pi)`: `derivOp 0` has eigenvalue `1` on `fourierMode ![1, 0]`
(with `ofSmooth` compatibility) and annihilates `const 1`, whereas `derivOp 0` is nonzero on the
Dirac delta distribution. -/
theorem exists_derivOp_eigenmode_two_pi :
    let f : SmoothTorusFun (Fin 2) (2 * Real.pi) := SmoothTorusFun.fourierMode ![1, 0]
    SmoothTorusFun.derivOp 0 f = f ∧
      SmoothTorusFun.derivOp 0 (SmoothTorusFun.const (1 : ℂ) :
        SmoothTorusFun (Fin 2) (2 * Real.pi)) = 0 ∧
      derivOp 0 (ofSmooth f) = ofSmooth f ∧
      derivOp 0 (dirac (0 : Fin 2 → AddCircle (2 * Real.pi))) ≠ 0 := by
  refine ⟨?_, SmoothTorusFun.derivOp_const 0 1, ?_, ?_⟩
  · simpa using SmoothTorusFun.derivOp_fourierMode_two_pi (0 : Fin 2) ![1, 0]
  · rw [derivOp_ofSmooth]
    exact congrArg ofSmooth (by simpa using SmoothTorusFun.derivOp_fourierMode_two_pi 0 ![1, 0])
  · intro h
    have hcoeff := congrArg (fun u : TorusDistribution (Fin 2) (2 * Real.pi) ↦
      u.fourierCoeff ![1, 0]) h
    simp only [fourierCoeff_derivOp_two_pi, Matrix.cons_val_zero, Int.cast_one,
      fourierCoeff_dirac_zero, fourierCoeff_zero] at hcoeff
    norm_num at hcoeff

end Witnesses

end Operations

end TorusDistribution

end PaperLib
