/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.RealLineH2
public import PaperLib.Analysis.WholeSpaceSchrodinger.RellichPotential
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
import TauCeti.Analysis.Sobolev.W1p.LocalCompactness
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Whole-Line Elliptic Regularity, Fredholm Theory, and Nemytskii Calculus

Whole-line one-dimensional elliptic equations and second-order nonlinear ODEs on
`H¹(ℝ) = TauCeti.W1p (volume : Measure ℝ) ⊤ 2` and
`H²(ℝ) = TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 2`:

1. **Continuous representatives, evaluation, decay, and Agmon bounds**: `h1ContCLM`, `h2ContCLM`,
   `h2DerivContCLM`, `h1EvalCLM`, `h2EvalCLM`, `h2DerivEvalCLM`, weak-to-pointwise convergence,
   whole-line decay at `±∞`, and `(h1ContCLM u x)^2 ≤ ‖h1ValueL u‖ * ‖h1DerivL u‖`.
2. **Weak-to-classical regularity & smoothness bootstrap**: `hasDerivAt_h1ContCLM_of_ae_eq`,
   `hasDerivAt_h2ContCLM`, `contDiff_two_h2ContCLM_of_ae_eq`,
   `contDiff_two_h1ContCLM_of_weakSecondDeriv`, and `contDiff_of_iteratedDeriv_two_eq`.
3. **Bounded & compact multiplication operators**: `mulLpL2OfBoundedContinuous`,
   `mulH1ToL2OfCompactSupport`, and `mulH2ToL2OfCompactSupport` via local Rellich compactness.
4. **Fredholmness & invertibility of `ξ ↦ ξ'' - a ξ`**: `linEllipticConstCLM`,
   `linEllipticConstCLE`, `schrodingerOpCLM`, `isFredholm_schrodingerOpCLM`,
   `index_schrodingerOpCLM_eq_zero`, `injective_schrodingerOpCLM_of_pos`, and `schrodingerOpCLE`.
5. **`C¹` Nemytskii composition operators**: `nemytskiiH1`, `nemytskiiH2` (`F ∈ C²(ℝ)`, `F 0 = 0`),
   Fréchet derivatives, `ContDiff ℝ 1`, and `HasStrictFDerivAt`.
6. **Positive & sharpness witnesses**: `gaussianSchrodingerCLE` (`1 + exp (-x²)`) and
   `not_surjective_linEllipticConstCLM_zero` (sharpness of `0 < c`).

## Main declarations

* `RealLineElliptic.h1ContCLM`, `RealLineElliptic.h2ContCLM`, `RealLineElliptic.h2DerivContCLM`,
  `RealLineElliptic.h1EvalCLM`, `RealLineElliptic.h2EvalCLM`, `RealLineElliptic.h2DerivEvalCLM`,
  `RealLineElliptic.tendsto_h1ContCLM_of_tendsto_toWeakSpace`,
  `RealLineElliptic.tendsto_h1ContCLM_atTop`, `RealLineElliptic.tendsto_h1ContCLM_atBot`,
  `RealLineElliptic.h1ContCLM_sq_le`, `RealLineElliptic.abs_h1ContCLM_le_norm`,
  `RealLineElliptic.hasDerivAt_h1ContCLM_of_ae_eq`, `RealLineElliptic.hasDerivAt_h2ContCLM`,
  `RealLineElliptic.hasDerivAt_h2DerivContCLM_of_ae_eq`,
  `RealLineElliptic.contDiff_two_h2ContCLM_of_ae_eq`,
  `RealLineElliptic.contDiff_two_h1ContCLM_of_weakSecondDeriv`,
  `RealLineElliptic.contDiff_of_iteratedDeriv_two_eq`,
  `RealLineElliptic.mulLpL2OfBoundedContinuous`, `RealLineElliptic.mulH1ToL2OfCompactSupport`,
  `RealLineElliptic.isCompactOperator_mulH1ToL2OfCompactSupport`,
  `RealLineElliptic.mulH2ToL2OfCompactSupport`,
  `RealLineElliptic.isCompactOperator_mulH2ToL2OfCompactSupport`,
  `RealLineElliptic.linEllipticConstCLM`, `RealLineElliptic.linEllipticConstCLE`,
  `RealLineElliptic.schrodingerOpCLM`, `RealLineElliptic.isFredholm_schrodingerOpCLM`,
  `RealLineElliptic.index_schrodingerOpCLM_eq_zero`,
  `RealLineElliptic.injective_schrodingerOpCLM_of_pos`, `RealLineElliptic.schrodingerOpCLE`,
  `RealLineElliptic.nemytskiiH1`, `RealLineElliptic.nemytskiiH1DerivCLM`,
  `RealLineElliptic.hasFDerivAt_nemytskiiH1`, `RealLineElliptic.contDiff_one_nemytskiiH1`,
  `RealLineElliptic.hasStrictFDerivAt_nemytskiiH1`, `RealLineElliptic.nemytskiiH2`,
  `RealLineElliptic.nemytskiiH2DerivCLM`, `RealLineElliptic.hasFDerivAt_nemytskiiH2`,
  `RealLineElliptic.contDiff_one_nemytskiiH2`, `RealLineElliptic.hasStrictFDerivAt_nemytskiiH2`,
  `RealLineElliptic.gaussianShiftBCF`, `RealLineElliptic.gaussianSchrodingerCLE`,
  `RealLineElliptic.not_surjective_linEllipticConstCLM_zero`

## References

* Urs Frauenfelder, *The Gradient flow equation of Rabinowitz action functional in a
  symplectization*, arXiv:2202.00281 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set TauCeti TopologicalSpace intervalIntegral
open scoped BoundedContinuousFunction ContDiff Distributions ENNReal InnerProductSpace Interval
  NNReal Topology

namespace RealLineElliptic

/-! ### Section 1: Canonical bounded continuous representatives & evaluation CLMs -/

private lemma finrank_real_lt_two' : (Module.finrank ℝ ℝ : ℝ≥0) < (2 : ℝ≥0) := by simp

local instance instFactOneLeTwoRealLineElliptic : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

local instance instIsOpenPosMeasureRealLineElliptic :
    (volume : Measure ℝ).IsOpenPosMeasure := inferInstance

/-- Canonical bounded continuous representative operator `H¹(ℝ) →L[ℝ] C_b(ℝ, ℝ)`. -/
def h1ContCLM : W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] (ℝ →ᵇ ℝ) :=
  HolderSpace.toBoundedContinuousFunctionCLM.comp
    (W1p.morreyEmbedding (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0)) finrank_real_lt_two')

/-- Definitional expansion of `h1ContCLM`. -/
theorem h1ContCLM_def :
    h1ContCLM = HolderSpace.toBoundedContinuousFunctionCLM.comp
      (W1p.morreyEmbedding (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0))
        (by simp : (Module.finrank ℝ ℝ : ℝ≥0) < (2 : ℝ≥0))) := (rfl)

/-- `h1ContCLM u` agrees almost everywhere on `ℝ` with `h1ValueL u`. -/
theorem h1ContCLM_ae_eq (u : W1p (volume : Measure ℝ) ⊤ 2) :
    (h1ContCLM u : ℝ → ℝ) =ᵐ[volume] h1ValueL u := by
  let u' : W1p (volume : Measure ℝ) ⊤ ((2 : ℝ≥0) : ℝ≥0∞) := u
  have h1 (x : ℝ) : h1ContCLM u x =
      W1p.morreyEmbedding (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0))
        finrank_real_lt_two' u' x := by
    change (HolderSpace.toBoundedContinuousFunctionCLM
      (W1p.morreyEmbedding (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0))
        finrank_real_lt_two' u')) x = _
    simp only [HolderSpace.toBoundedContinuousFunctionCLM_apply,
      HolderSpace.toBoundedContinuousFunction_apply]
  filter_upwards [W1p.value_ae_eq_morreyEmbedding (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0))
    finrank_real_lt_two' u'] with x hx
  rw [h1 x, coeFn_h1ValueL]; exact hx.symm

/-- `h1ValueL u` agrees almost everywhere on `ℝ` with `h1ContCLM u`. -/
theorem h1ValueL_ae_eq_h1ContCLM (u : W1p (volume : Measure ℝ) ⊤ 2) :
    (h1ValueL u : ℝ → ℝ) =ᵐ[volume] h1ContCLM u := (h1ContCLM_ae_eq u).symm

/-- Any continuous function agreeing a.e. with `h1ValueL u` coincides everywhere with `h1ContCLM u`.
-/
theorem h1ContCLM_eq_of_continuous_ae_eq (u : W1p (volume : Measure ℝ) ⊤ 2) {f : ℝ → ℝ}
    (hf : Continuous f) (hae : (h1ValueL u : ℝ → ℝ) =ᵐ[volume] f) (x : ℝ) :
    h1ContCLM u x = f x :=
  congrFun ((Continuous.ae_eq_iff_eq (volume : Measure ℝ) (h1ContCLM u).continuous hf).mp
    ((h1ContCLM_ae_eq u).trans hae)) x

/-- The bounded continuous representative determines an element of `H¹(ℝ)` uniquely. -/
theorem h1ContCLM_injective : Function.Injective h1ContCLM := fun u v h ↦
  h1ValueL_injective <| Lp.ext <|
    (h1ContCLM_ae_eq u).symm.trans ((congrArg (fun g : ℝ →ᵇ ℝ ↦ (g : ℝ → ℝ)) h) ▸
      h1ContCLM_ae_eq v)

/-- Canonical bounded continuous representative operator `H²(ℝ) →L[ℝ] C_b(ℝ, ℝ)`. -/
def h2ContCLM : Wkp (volume : Measure ℝ) ⊤ 2 2 →L[ℝ] (ℝ →ᵇ ℝ) := h1ContCLM.comp h2ToH1L

/-- `h2ContCLM` as a composition. -/
theorem h2ContCLM_def : h2ContCLM = h1ContCLM.comp h2ToH1L := (rfl)

@[grind =] theorem h2ContCLM_apply (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    h2ContCLM u = h1ContCLM (h2ToH1L u) := (rfl)

/-- `h2ContCLM u` agrees almost everywhere on `ℝ` with `h2ValueL u`. -/
theorem h2ContCLM_ae_eq (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    (h2ContCLM u : ℝ → ℝ) =ᵐ[volume] h2ValueL u := by
  rw [h2ContCLM_apply, h2ValueL_apply]; exact h1ContCLM_ae_eq (h2ToH1L u)

/-- Any continuous function agreeing a.e. with `h2ValueL u` coincides everywhere with `h2ContCLM u`.
-/
theorem h2ContCLM_eq_of_continuous_ae_eq (u : Wkp (volume : Measure ℝ) ⊤ 2 2) {f : ℝ → ℝ}
    (hf : Continuous f) (hae : (h2ValueL u : ℝ → ℝ) =ᵐ[volume] f) (x : ℝ) :
    h2ContCLM u x = f x := by
  rw [h2ValueL_apply] at hae; exact h1ContCLM_eq_of_continuous_ae_eq (h2ToH1L u) hf hae x

/-- The bounded continuous representative determines an element of `H²(ℝ)` uniquely. -/
theorem h2ContCLM_injective : Function.Injective h2ContCLM :=
  h1ContCLM_injective.comp h2ToH1L_injective

/-- Canonical bounded continuous first-derivative representative `H²(ℝ) →L[ℝ] C_b(ℝ, ℝ)`. -/
def h2DerivContCLM : Wkp (volume : Measure ℝ) ⊤ 2 2 →L[ℝ] (ℝ →ᵇ ℝ) :=
  h1ContCLM.comp h2DerivToH1L

/-- Definitional expansion of `h2DerivContCLM`. -/
theorem h2DerivContCLM_def : h2DerivContCLM = h1ContCLM.comp h2DerivToH1L := (rfl)

@[grind =] theorem h2DerivContCLM_apply (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    h2DerivContCLM u = h1ContCLM (h2DerivToH1L u) := (rfl)

/-- `h2DerivContCLM u` agrees almost everywhere on `ℝ` with `h2DerivL u`. -/
theorem h2DerivContCLM_ae_eq (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    (h2DerivContCLM u : ℝ → ℝ) =ᵐ[volume] h2DerivL u := by
  rw [h2DerivContCLM_apply, ← h1ValueL_h2DerivToH1L u]; exact h1ContCLM_ae_eq (h2DerivToH1L u)

/-- Any continuous function agreeing a.e. with `h2DerivL u` equals `h2DerivContCLM u`. -/
theorem h2DerivContCLM_eq_of_continuous_ae_eq (u : Wkp (volume : Measure ℝ) ⊤ 2 2) {f : ℝ → ℝ}
    (hf : Continuous f) (hae : (h2DerivL u : ℝ → ℝ) =ᵐ[volume] f) (x : ℝ) :
    h2DerivContCLM u x = f x := by
  rw [← h1ValueL_h2DerivToH1L u] at hae
  exact h1ContCLM_eq_of_continuous_ae_eq (h2DerivToH1L u) hf hae x

/-- Pointwise evaluation at `x : ℝ` on `H¹(ℝ)`. -/
def h1EvalCLM (x : ℝ) : W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] ℝ :=
  (BoundedContinuousFunction.evalCLM ℝ x).comp h1ContCLM

/-- Definitional expansion of `h1EvalCLM`. -/
theorem h1EvalCLM_def (x : ℝ) :
    h1EvalCLM x = (BoundedContinuousFunction.evalCLM ℝ x).comp h1ContCLM := (rfl)

@[grind =] theorem h1EvalCLM_apply (x : ℝ) (u : W1p (volume : Measure ℝ) ⊤ 2) :
    h1EvalCLM x u = h1ContCLM u x := (rfl)

/-- Pointwise evaluation at `x : ℝ` on `H²(ℝ)`. -/
def h2EvalCLM (x : ℝ) : Wkp (volume : Measure ℝ) ⊤ 2 2 →L[ℝ] ℝ :=
  (BoundedContinuousFunction.evalCLM ℝ x).comp h2ContCLM

/-- Definitional expansion of `h2EvalCLM`. -/
theorem h2EvalCLM_def (x : ℝ) :
    h2EvalCLM x = (BoundedContinuousFunction.evalCLM ℝ x).comp h2ContCLM := (rfl)

@[grind =] theorem h2EvalCLM_apply (x : ℝ) (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    h2EvalCLM x u = h2ContCLM u x := (rfl)

/-- Pointwise derivative evaluation at `x : ℝ` on `H²(ℝ)`. -/
def h2DerivEvalCLM (x : ℝ) : Wkp (volume : Measure ℝ) ⊤ 2 2 →L[ℝ] ℝ :=
  (BoundedContinuousFunction.evalCLM ℝ x).comp h2DerivContCLM

/-- Definitional expansion of `h2DerivEvalCLM`. -/
theorem h2DerivEvalCLM_def (x : ℝ) :
    h2DerivEvalCLM x = (BoundedContinuousFunction.evalCLM ℝ x).comp h2DerivContCLM := (rfl)

@[grind =] theorem h2DerivEvalCLM_apply (x : ℝ) (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    h2DerivEvalCLM x u = h2DerivContCLM u x := (rfl)

section WeakToPointwise

variable {ι : Type*} {l : Filter ι}

/-- Weak convergence in `H¹(ℝ)` implies pointwise convergence of `h1ContCLM` at every `x : ℝ`. -/
theorem tendsto_h1ContCLM_of_tendsto_toWeakSpace {u : ι → W1p (volume : Measure ℝ) ⊤ 2}
    {u₀ : W1p (volume : Measure ℝ) ⊤ 2}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ (W1p (volume : Measure ℝ) ⊤ 2) (u n)) l
      (𝓝 (toWeakSpace ℝ (W1p (volume : Measure ℝ) ⊤ 2) u₀))) (x : ℝ) :
    Tendsto (fun n ↦ h1ContCLM (u n) x) l (𝓝 (h1ContCLM u₀ x)) :=
  tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu (h1EvalCLM x)

/-- Weak convergence in `H²(ℝ)` implies pointwise convergence of `h2ContCLM` at every `x : ℝ`. -/
theorem tendsto_h2ContCLM_of_tendsto_toWeakSpace {u : ι → Wkp (volume : Measure ℝ) ⊤ 2 2}
    {u₀ : Wkp (volume : Measure ℝ) ⊤ 2 2}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ (Wkp (volume : Measure ℝ) ⊤ 2 2) (u n)) l
      (𝓝 (toWeakSpace ℝ (Wkp (volume : Measure ℝ) ⊤ 2 2) u₀))) (x : ℝ) :
    Tendsto (fun n ↦ h2ContCLM (u n) x) l (𝓝 (h2ContCLM u₀ x)) :=
  tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu (h2EvalCLM x)

/-- Weak convergence in `H²(ℝ)` implies pointwise convergence of `h2DerivContCLM`. -/
theorem tendsto_h2DerivContCLM_of_tendsto_toWeakSpace {u : ι → Wkp (volume : Measure ℝ) ⊤ 2 2}
    {u₀ : Wkp (volume : Measure ℝ) ⊤ 2 2}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ (Wkp (volume : Measure ℝ) ⊤ 2 2) (u n)) l
      (𝓝 (toWeakSpace ℝ (Wkp (volume : Measure ℝ) ⊤ 2 2) u₀))) (x : ℝ) :
    Tendsto (fun n ↦ h2DerivContCLM (u n) x) l (𝓝 (h2DerivContCLM u₀ x)) :=
  tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu (h2DerivEvalCLM x)

end WeakToPointwise

private lemma h1ContCLM_eq_intervalRepresentativeL {a b : ℝ} (hab : a < b)
    (u : W1p (volume : Measure ℝ) ⊤ 2) {x : ℝ} (hx : x ∈ Icc a b) :
    h1ContCLM u x =
      W1p.intervalRepresentativeL hab (W1p.restrictL (le_top : ⟨Ioo a b, isOpen_Ioo⟩ ≤ ⊤) u)
        ⟨x, hx⟩ := by
  have h1 : (h1ContCLM u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] W1p.value u :=
    (ae_restrict_of_ae (h1ContCLM_ae_eq u)).mono fun t ht ↦ by
      simpa only [coeFn_h1ValueL] using ht
  have hae := h1.trans ((W1p.value_restrictL_ae (le_top : ⟨Ioo a b, isOpen_Ioo⟩ ≤ ⊤) u).symm.trans
    (W1p.value_ae_eq_intervalRepresentativeL hab _))
  rw [restrict_Ioo_eq_restrict_Icc] at hae
  simpa only [Function.comp_apply, projIcc_of_mem hab.le hx] using
    Measure.eqOn_Icc_of_ae_eq volume hab.ne hae (h1ContCLM u).continuous.continuousOn
      ((W1p.intervalRepresentativeL hab _).continuous.comp continuous_projIcc).continuousOn hx

private lemma h1ContCLM_sub_eq_integral_h1DerivL_of_le (u : W1p (volume : Measure ℝ) ⊤ 2)
    {a b : ℝ} (hab : a ≤ b) :
    h1ContCLM u b - h1ContCLM u a = ∫ t in a..b, (h1DerivL u : ℝ → ℝ) t := by
  rcases hab.eq_or_lt with rfl | hlt; · simp
  let I : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  rw [h1ContCLM_eq_intervalRepresentativeL hlt u (right_mem_Icc.mpr hab),
    h1ContCLM_eq_intervalRepresentativeL hlt u (left_mem_Icc.mpr hab),
    ← W1p.integral_gradient_eq_intervalRepresentativeL_sub hlt (W1p.restrictL (le_top : I ≤ ⊤) u)
      ⟨a, left_mem_Icc.mpr hab⟩ ⟨b, right_mem_Icc.mpr hab⟩]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
      (W1p.gradient_restrictL_ae (le_top : I ≤ ⊤) u), volume.ae_ne b] with t ht htb hmem
  rw [uIoc_of_le hab] at hmem
  rw [ht ⟨hmem.1, lt_of_le_of_ne hmem.2 htb⟩, coeFn_h1DerivL]

/-- **Exact whole-line FTC for `H¹(ℝ)`**:
`h1ContCLM u b - h1ContCLM u a = ∫ t in a..b, h1DerivL u t`. -/
theorem h1ContCLM_sub_eq_integral_h1DerivL (u : W1p (volume : Measure ℝ) ⊤ 2) (a b : ℝ) :
    h1ContCLM u b - h1ContCLM u a = ∫ t in a..b, (h1DerivL u : ℝ → ℝ) t := by
  rcases le_total a b with hab | hba
  · exact h1ContCLM_sub_eq_integral_h1DerivL_of_le u hab
  · rw [intervalIntegral.integral_symm, ← h1ContCLM_sub_eq_integral_h1DerivL_of_le u hba, neg_sub]

/-- **Exact quadratic FTC identity on `ℝ`**:
`(h1ContCLM u b)^2 - (h1ContCLM u a)^2 = 2 * ∫ t in a..b, h1ContCLM u t * h1DerivL u t`. -/
theorem h1ContCLM_sq_sub_eq_two_mul_integral (u : W1p (volume : Measure ℝ) ⊤ 2)
    {a b : ℝ} (hab : a ≤ b) :
    (h1ContCLM u b) ^ 2 - (h1ContCLM u a) ^ 2 =
      2 * ∫ t in a..b, h1ContCLM u t * (h1DerivL u : ℝ → ℝ) t := by
  rcases hab.eq_or_lt with rfl | hlt; · simp
  let I : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  have hibp := W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hlt
    (W1p.restrictL (le_top : I ≤ ⊤) u) (W1p.restrictL (le_top : I ≤ ⊤) u)
  simp only [W1p.intervalTraceL_apply] at hibp
  rw [← h1ContCLM_eq_intervalRepresentativeL hlt u (left_mem_Icc.mpr hab),
    ← h1ContCLM_eq_intervalRepresentativeL hlt u (right_mem_Icc.mpr hab)] at hibp
  have hint1 : ∫ t in a..b, W1p.intervalRepresentativeL hlt (W1p.restrictL (le_top : I ≤ ⊤) u)
        (projIcc a b hab t) * W1p.gradient (W1p.restrictL (le_top : I ≤ ⊤) u) t =
      ∫ t in a..b, h1ContCLM u t * (h1DerivL u : ℝ → ℝ) t := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
        (W1p.gradient_restrictL_ae (le_top : I ≤ ⊤) u), volume.ae_ne b] with t ht htb hmem
    rw [uIoc_of_le hab] at hmem
    have htI : t ∈ Ioo a b := ⟨hmem.1, lt_of_le_of_ne hmem.2 htb⟩
    rw [projIcc_of_mem hab (Ioo_subset_Icc_self htI),
      ← h1ContCLM_eq_intervalRepresentativeL hlt u (Ioo_subset_Icc_self htI), ht htI,
      coeFn_h1DerivL]
  have hint2 := (intervalIntegral.integral_congr (μ := volume) (a := a) (b := b)
    fun _ _ ↦ mul_comm _ _).trans hint1
  rw [hint1, hint2, ← sq, ← sq] at hibp; linarith

private lemma integrable_h1ContCLM_sq (u : W1p (volume : Measure ℝ) ⊤ 2) :
    Integrable (fun t : ℝ ↦ (h1ContCLM u t) ^ 2) volume := by
  have hmem : MemLp (fun t : ℝ ↦ h1ContCLM u t) 2 volume :=
    (Lp.memLp (h1ValueL u)).ae_eq (h1ContCLM_ae_eq u).symm
  simpa only [Real.norm_eq_abs, sq_abs] using
    (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem

private lemma integrable_h1ContCLM_mul_deriv (u : W1p (volume : Measure ℝ) ⊤ 2) :
    Integrable (fun t : ℝ ↦ h1ContCLM u t * (h1DerivL u : ℝ → ℝ) t) volume :=
  ((Lp.memLp (h1ValueL u)).ae_eq (h1ContCLM_ae_eq u).symm).integrable_mul
    (Lp.memLp (h1DerivL u))

private lemma tendsto_zero_of_sq_tendsto_of_integrable {f : ℝ → ℝ}
    (hf_sq : Integrable (fun t ↦ f t ^ 2) volume) {l : Filter ℝ} [l.NeBot] {L : ℝ}
    (hsq : Tendsto (fun x ↦ f x ^ 2) l (𝓝 L))
    (hray : ∀ ε > 0, (∀ᶠ x in l, ε < f x ^ 2) →
      ∃ s : Set ℝ, MeasurableSet s ∧ volume s = ⊤ ∧ ∀ y ∈ s, ε ≤ f y ^ 2) :
    Tendsto f l (𝓝 0) := by
  have hL0 : L = 0 := by
    by_contra hne
    have hL_pos : 0 < L := lt_of_le_of_ne (ge_of_tendsto' hsq fun _ ↦ sq_nonneg _) (Ne.symm hne)
    obtain ⟨s, hs_meas, hs_top, hbound⟩ := hray (L / 2) (half_pos hL_pos)
      (hsq.eventually (Ioi_mem_nhds (half_lt_self hL_pos)))
    have hconst : IntegrableOn (fun _ : ℝ ↦ L / 2) s volume :=
      hf_sq.integrableOn.mono' aestronglyMeasurable_const <|
        (ae_restrict_mem hs_meas).mono fun x hx ↦ by
          rw [Real.norm_of_nonneg (half_pos hL_pos).le]; exact hbound x hx
    have hlt :=
      ((integrable_const_iff.mp hconst).resolve_left (half_pos hL_pos).ne').measure_univ_lt_top
    rw [Measure.restrict_apply_univ] at hlt; exact hlt.ne hs_top
  rw [hL0] at hsq
  exact tendsto_zero_iff_norm_tendsto_zero.mpr <| by
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero, ← Real.norm_eq_abs] using
      (Real.continuous_sqrt.tendsto 0).comp hsq

/-- **Whole-line decay at `+∞`**: `h1ContCLM u x → 0` as `x → +∞` for every `u ∈ H¹(ℝ)`. -/
theorem tendsto_h1ContCLM_atTop (u : W1p (volume : Measure ℝ) ⊤ 2) :
    Tendsto (h1ContCLM u) atTop (𝓝 0) := by
  refine tendsto_zero_of_sq_tendsto_of_integrable (integrable_h1ContCLM_sq u)
    (L := (h1ContCLM u 0) ^ 2 +
      2 * ∫ t in Ioi (0 : ℝ), h1ContCLM u t * (h1DerivL u : ℝ → ℝ) t) ?_ fun ε _ hε ↦ ?_
  · refine (tendsto_const_nhds.add ((intervalIntegral_tendsto_integral_Ioi 0
      (integrable_h1ContCLM_mul_deriv u).integrableOn tendsto_id).const_mul 2)).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    dsimp only [id_eq]; linarith [h1ContCLM_sq_sub_eq_two_mul_integral u hx]
  · obtain ⟨M, hM⟩ := eventually_atTop.mp hε
    exact ⟨Ioi M, measurableSet_Ioi, by simp, fun y hy ↦ (hM y hy.le).le⟩

/-- **Whole-line decay at `-∞`**: `h1ContCLM u x → 0` as `x → -∞` for every `u ∈ H¹(ℝ)`. -/
theorem tendsto_h1ContCLM_atBot (u : W1p (volume : Measure ℝ) ⊤ 2) :
    Tendsto (h1ContCLM u) atBot (𝓝 0) := by
  refine tendsto_zero_of_sq_tendsto_of_integrable (integrable_h1ContCLM_sq u)
    (L := (h1ContCLM u 0) ^ 2 -
      2 * ∫ t in Iic (0 : ℝ), h1ContCLM u t * (h1DerivL u : ℝ → ℝ) t) ?_ fun ε _ hε ↦ ?_
  · refine (tendsto_const_nhds.sub ((intervalIntegral_tendsto_integral_Iic 0
      (integrable_h1ContCLM_mul_deriv u).integrableOn tendsto_id).const_mul 2)).congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
    dsimp only [id_eq]; linarith [h1ContCLM_sq_sub_eq_two_mul_integral u hx]
  · obtain ⟨M, hM⟩ := eventually_atBot.mp hε
    exact ⟨Iic M, measurableSet_Iic, by simp, fun y hy ↦ (hM y hy).le⟩

/-- Whole-line decay of `h2ContCLM u` at `+∞` for `u ∈ H²(ℝ)`. -/
theorem tendsto_h2ContCLM_atTop (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    Tendsto (h2ContCLM u) atTop (𝓝 0) := tendsto_h1ContCLM_atTop (h2ToH1L u)

/-- Whole-line decay of `h2ContCLM u` at `-∞` for `u ∈ H²(ℝ)`. -/
theorem tendsto_h2ContCLM_atBot (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    Tendsto (h2ContCLM u) atBot (𝓝 0) := tendsto_h1ContCLM_atBot (h2ToH1L u)

/-- Whole-line decay of `h2DerivContCLM u` at `+∞` for `u ∈ H²(ℝ)`. -/
theorem tendsto_h2DerivContCLM_atTop (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    Tendsto (h2DerivContCLM u) atTop (𝓝 0) := tendsto_h1ContCLM_atTop (h2DerivToH1L u)

/-- Whole-line decay of `h2DerivContCLM u` at `-∞` for `u ∈ H²(ℝ)`. -/
theorem tendsto_h2DerivContCLM_atBot (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    Tendsto (h2DerivContCLM u) atBot (𝓝 0) := tendsto_h1ContCLM_atBot (h2DerivToH1L u)

/-- **Sharp whole-line Agmon inequality**: for every `u ∈ H¹(ℝ)` and `x ∈ ℝ`,
`(h1ContCLM u x)^2 ≤ ‖h1ValueL u‖ * ‖h1DerivL u‖`. -/
theorem h1ContCLM_sq_le (u : W1p (volume : Measure ℝ) ⊤ 2) (x : ℝ) :
    (h1ContCLM u x) ^ 2 ≤ ‖h1ValueL u‖ * ‖h1DerivL u‖ := by
  have hni_le {a b : ℝ} (hab : a ≤ b) {s : Set ℝ} (hs : Ioc a b ⊆ s) :
      |∫ t in a..b, h1ContCLM u t * (h1DerivL u : ℝ → ℝ) t| ≤
        ∫ t in s, |h1ContCLM u t * (h1DerivL u : ℝ → ℝ) t| := by
    have h1 : |∫ t in a..b, h1ContCLM u t * (h1DerivL u : ℝ → ℝ) t| ≤
        ∫ t in Ioc a b, |h1ContCLM u t * (h1DerivL u : ℝ → ℝ) t| := by
      simpa only [Real.norm_eq_abs, uIoc_of_le hab] using
        intervalIntegral.norm_integral_le_integral_norm_uIoc
          (a := a) (b := b) (μ := volume) (f := fun t ↦ h1ContCLM u t * (h1DerivL u : ℝ → ℝ) t)
    have h2 : ∫ t in Ioc a b, |h1ContCLM u t * (h1DerivL u : ℝ → ℝ) t| ≤
        ∫ t in s, |h1ContCLM u t * (h1DerivL u : ℝ → ℝ) t| := by
      simpa only [Real.norm_eq_abs] using
        setIntegral_mono_set (integrable_h1ContCLM_mul_deriv u).norm.integrableOn
          (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun _ ht ↦ hs ht)
    exact h1.trans h2
  have hleft : (h1ContCLM u x) ^ 2 ≤
      2 * ∫ t in Iic x, |h1ContCLM u t * (h1DerivL u : ℝ → ℝ) t| := by
    refine le_of_tendsto (by simpa only [zero_pow two_ne_zero, sub_zero] using
        tendsto_const_nhds.sub ((tendsto_h1ContCLM_atBot u).pow 2)) ?_
    filter_upwards [eventually_le_atBot x] with a ha
    rw [h1ContCLM_sq_sub_eq_two_mul_integral u ha]
    linarith [le_abs_self (∫ t in a..x, h1ContCLM u t * (h1DerivL u : ℝ → ℝ) t),
      hni_le (s := Iic x) ha (fun _ ht ↦ ht.2)]
  have hright : (h1ContCLM u x) ^ 2 ≤
      2 * ∫ t in Ioi x, |h1ContCLM u t * (h1DerivL u : ℝ → ℝ) t| := by
    refine le_of_tendsto (by simpa only [zero_pow two_ne_zero, sub_zero] using
        tendsto_const_nhds.sub ((tendsto_h1ContCLM_atTop u).pow 2)) ?_
    filter_upwards [eventually_ge_atTop x] with b hb
    have hftc := h1ContCLM_sq_sub_eq_two_mul_integral u hb
    linarith [neg_abs_le (∫ t in x..b, h1ContCLM u t * (h1DerivL u : ℝ → ℝ) t),
      hni_le (s := Ioi x) hb (fun _ ht ↦ ht.1)]
  have hsplit : (∫ t in Iic x, |h1ContCLM u t * (h1DerivL u : ℝ → ℝ) t|) +
      (∫ t in Ioi x, |h1ContCLM u t * (h1DerivL u : ℝ → ℝ) t|) =
      ∫ t : ℝ, |h1ContCLM u t * (h1DerivL u : ℝ → ℝ) t| := by
    simpa only [Iic_union_Ioi, setIntegral_univ] using
      (setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        (integrable_h1ContCLM_mul_deriv u).abs.integrableOn
        (integrable_h1ContCLM_mul_deriv u).abs.integrableOn).symm
  have hcs : ∫ t : ℝ, |h1ContCLM u t * (h1DerivL u : ℝ → ℝ) t| ≤
      ‖h1ValueL u‖ * ‖h1DerivL u‖ := by
    have hsq := sq_integral_mul_le_integral_sq_mul_integral_sq
      (((Lp.memLp (h1ValueL u)).ae_eq (h1ContCLM_ae_eq u).symm).norm)
      (Lp.memLp (h1DerivL u)).norm
    have hval_sq : ∫ t : ℝ, (h1ContCLM u t) ^ 2 = ‖h1ValueL u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae ((h1ContCLM_ae_eq u).mono fun t ht ↦ by
        simp only [RCLike.inner_apply, conj_trivial, ht, sq])
    have hder_sq : ∫ t : ℝ, (h1DerivL u : ℝ → ℝ) t ^ 2 = ‖h1DerivL u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (Eventually.of_forall fun t ↦ by
        simp only [RCLike.inner_apply, conj_trivial, sq])
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    rw [hval_sq, hder_sq, ← mul_pow] at hsq
    have hle := sq_le_sq.mp hsq
    rw [abs_of_nonneg (integral_nonneg fun _ ↦ by positivity),
      abs_of_nonneg (by positivity)] at hle
    simpa only [abs_mul] using hle
  linarith

/-- Sharp `L^∞` embedding bound on `ℝ`: `|h1ContCLM u x| ≤ ‖u‖` for every `u ∈ H¹(ℝ)`. -/
theorem abs_h1ContCLM_le_norm (u : W1p (volume : Measure ℝ) ⊤ 2) (x : ℝ) :
    |h1ContCLM u x| ≤ ‖u‖ := by
  have hsq : |h1ContCLM u x| ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [sq_abs, norm_sq_h1_eq u]
    nlinarith [h1ContCLM_sq_le u x, sq_nonneg (‖h1ValueL u‖ - ‖h1DerivL u‖),
      sq_nonneg ‖h1ValueL u‖, sq_nonneg ‖h1DerivL u‖]
  rwa [sq_le_sq, abs_of_nonneg (abs_nonneg _), abs_of_nonneg (norm_nonneg _)] at hsq

/-- Uniform bound `‖h1ContCLM u‖ ≤ ‖u‖` for all `u ∈ H¹(ℝ)`. -/
theorem norm_h1ContCLM_apply_le (u : W1p (volume : Measure ℝ) ⊤ 2) : ‖h1ContCLM u‖ ≤ ‖u‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg u)).mpr fun x ↦ abs_h1ContCLM_le_norm u x

/-- Contraction bound `‖h1ContCLM‖ ≤ 1`. -/
theorem norm_h1ContCLM_le_one : ‖h1ContCLM‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun u ↦ by simpa only [one_mul] using norm_h1ContCLM_apply_le u

/-- Contraction bound `‖h1EvalCLM x‖ ≤ 1` for every `x : ℝ`. -/
theorem norm_h1EvalCLM_le_one (x : ℝ) : ‖h1EvalCLM x‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun u ↦ by
    simpa only [h1EvalCLM_apply, Real.norm_eq_abs, one_mul] using abs_h1ContCLM_le_norm u x

/-- Agmon inequality for `H²(ℝ)` values: `(h2ContCLM u x)^2 ≤ ‖h2ValueL u‖ * ‖h2DerivL u‖`. -/
theorem h2ContCLM_sq_le (u : Wkp (volume : Measure ℝ) ⊤ 2 2) (x : ℝ) :
    (h2ContCLM u x) ^ 2 ≤ ‖h2ValueL u‖ * ‖h2DerivL u‖ := by
  rw [h2ContCLM_apply, h2ValueL_apply, h2DerivL_apply]; exact h1ContCLM_sq_le (h2ToH1L u) x

/-- Pointwise bound `|h2ContCLM u x| ≤ ‖u‖` for `u ∈ H²(ℝ)`. -/
theorem abs_h2ContCLM_le_norm (u : Wkp (volume : Measure ℝ) ⊤ 2 2) (x : ℝ) :
    |h2ContCLM u x| ≤ ‖u‖ :=
  (abs_h1ContCLM_le_norm (h2ToH1L u) x).trans (norm_h2ToH1L_le u)

/-- Agmon inequality for `H²(ℝ)` first derivatives:
`(h2DerivContCLM u x)^2 ≤ ‖h2DerivL u‖ * ‖h2SecondDerivL u‖`. -/
theorem h2DerivContCLM_sq_le (u : Wkp (volume : Measure ℝ) ⊤ 2 2) (x : ℝ) :
    (h2DerivContCLM u x) ^ 2 ≤ ‖h2DerivL u‖ * ‖h2SecondDerivL u‖ := by
  rw [h2DerivContCLM_apply, ← h1ValueL_h2DerivToH1L u, ← h1DerivL_h2DerivToH1L u]
  exact h1ContCLM_sq_le (h2DerivToH1L u) x

/-- Pointwise derivative bound `|h2DerivContCLM u x| ≤ ‖u‖` for `u ∈ H²(ℝ)`. -/
theorem abs_h2DerivContCLM_le_norm (u : Wkp (volume : Measure ℝ) ⊤ 2 2) (x : ℝ) :
    |h2DerivContCLM u x| ≤ ‖u‖ :=
  (abs_h1ContCLM_le_norm (h2DerivToH1L u) x).trans (norm_h2DerivToH1L_le u)

/-! ### Section 2: 1D weak-to-classical elliptic regularity & smoothness bootstrap -/

/-- If `u ∈ H¹(ℝ)` has a continuous weak derivative `g`, then `h1ContCLM u` is classically
differentiable everywhere on `ℝ` with derivative `g x` at `x`. -/
theorem hasDerivAt_h1ContCLM_of_ae_eq (u : W1p (volume : Measure ℝ) ⊤ 2) {g : ℝ → ℝ}
    (hg : Continuous g) (hae : (h1DerivL u : ℝ → ℝ) =ᵐ[volume] g) (x : ℝ) :
    HasDerivAt (h1ContCLM u) (g x) x := by
  have heq : (h1ContCLM u : ℝ → ℝ) = fun y ↦ h1ContCLM u 0 + ∫ t in (0 : ℝ)..y, g t := by
    ext y
    have hftc := h1ContCLM_sub_eq_integral_h1DerivL u 0 y
    have hint : ∫ t in (0 : ℝ)..y, (h1DerivL u : ℝ → ℝ) t = ∫ t in (0 : ℝ)..y, g t :=
      intervalIntegral.integral_congr_ae (hae.mono fun t ht _ ↦ ht)
    linarith
  rw [heq]
  exact (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 x)
    hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).const_add (h1ContCLM u 0)

/-- `deriv (h1ContCLM u) = g` for a continuous weak derivative `g`. -/
theorem deriv_h1ContCLM_of_ae_eq (u : W1p (volume : Measure ℝ) ⊤ 2) {g : ℝ → ℝ}
    (hg : Continuous g) (hae : (h1DerivL u : ℝ → ℝ) =ᵐ[volume] g) : deriv (h1ContCLM u) = g :=
  funext fun x ↦ (hasDerivAt_h1ContCLM_of_ae_eq u hg hae x).deriv

/-- Every `u ∈ H¹(ℝ)` with a continuous weak derivative has a `C¹` representative `h1ContCLM u`. -/
theorem contDiff_one_h1ContCLM_of_ae_eq (u : W1p (volume : Measure ℝ) ⊤ 2) {g : ℝ → ℝ}
    (hg : Continuous g) (hae : (h1DerivL u : ℝ → ℝ) =ᵐ[volume] g) : ContDiff ℝ 1 (h1ContCLM u) :=
  contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hasDerivAt_h1ContCLM_of_ae_eq u hg hae x).differentiableAt,
    by rwa [deriv_h1ContCLM_of_ae_eq u hg hae]⟩

/-- Every `u ∈ H²(ℝ)` has classically differentiable `h2ContCLM u` with derivative
`h2DerivContCLM u`. -/
theorem hasDerivAt_h2ContCLM (u : Wkp (volume : Measure ℝ) ⊤ 2 2) (x : ℝ) :
    HasDerivAt (h2ContCLM u) (h2DerivContCLM u x) x := by
  refine hasDerivAt_h1ContCLM_of_ae_eq (h2ToH1L u) (h2DerivContCLM u).continuous ?_ x
  rw [← h2DerivL_apply u]; exact (h2DerivContCLM_ae_eq u).symm

/-- `deriv (h2ContCLM u) = h2DerivContCLM u` for every `u ∈ H²(ℝ)`. -/
theorem deriv_h2ContCLM (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    deriv (h2ContCLM u) = h2DerivContCLM u := funext fun x ↦ (hasDerivAt_h2ContCLM u x).deriv

/-- Every `u ∈ H²(ℝ)` has a `C¹(ℝ)` representative `h2ContCLM u`. -/
theorem contDiff_one_h2ContCLM (u : Wkp (volume : Measure ℝ) ⊤ 2 2) : ContDiff ℝ 1 (h2ContCLM u) :=
  contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hasDerivAt_h2ContCLM u x).differentiableAt,
    by rw [deriv_h2ContCLM]; exact (h2DerivContCLM u).continuous⟩

/-- Continuous second weak derivative `f` gives `HasDerivAt (h2DerivContCLM u) (f x) x`. -/
theorem hasDerivAt_h2DerivContCLM_of_ae_eq (u : Wkp (volume : Measure ℝ) ⊤ 2 2) {f : ℝ → ℝ}
    (hf : Continuous f) (hae : (h2SecondDerivL u : ℝ → ℝ) =ᵐ[volume] f) (x : ℝ) :
    HasDerivAt (h2DerivContCLM u) (f x) x := by
  rw [← h1DerivL_h2DerivToH1L u] at hae
  exact hasDerivAt_h1ContCLM_of_ae_eq (h2DerivToH1L u) hf hae x

/-- Continuous second weak derivative `f` gives `ContDiff ℝ 2 (h2ContCLM u)`. -/
theorem contDiff_two_h2ContCLM_of_ae_eq (u : Wkp (volume : Measure ℝ) ⊤ 2 2) {f : ℝ → ℝ}
    (hf : Continuous f) (hae : (h2SecondDerivL u : ℝ → ℝ) =ᵐ[volume] f) :
    ContDiff ℝ 2 (h2ContCLM u) := by
  rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_h2ContCLM u x).differentiableAt, by simp, ?_⟩
  rw [deriv_h2ContCLM, ← h1DerivL_h2DerivToH1L u] at *
  exact contDiff_one_h1ContCLM_of_ae_eq (h2DerivToH1L u) hf hae

/-- Exact second derivative `iteratedDeriv 2 (h2ContCLM u) = f` from continuous second weak
derivative `f`. -/
theorem iteratedDeriv_two_h2ContCLM_of_ae_eq (u : Wkp (volume : Measure ℝ) ⊤ 2 2) {f : ℝ → ℝ}
    (hf : Continuous f) (hae : (h2SecondDerivL u : ℝ → ℝ) =ᵐ[volume] f) :
    iteratedDeriv 2 (h2ContCLM u) = f := by
  ext x; rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_h2ContCLM]
  exact (hasDerivAt_h2DerivContCLM_of_ae_eq u hf hae x).deriv

/-- Converting the test-function second-derivative pairing for `u ∈ H¹(ℝ)` with continuous `g`
into `HasWeakLineDerivOn volume ⊤ (h1DerivL u) g 1`. -/
theorem hasWeakLineDerivOn_h1DerivL_of_integral_testFunction (u : W1p (volume : Measure ℝ) ⊤ 2)
    {g : ℝ → ℝ} (hg : Continuous g)
    (htest : ∀ φ : 𝓓((⊤ : Opens ℝ), ℝ),
      ∫ x, deriv (φ : ℝ → ℝ) x * h1DerivL u x = -∫ x, (φ : ℝ → ℝ) x * g x) :
    HasWeakLineDerivOn (volume : Measure ℝ) ⊤ (h1DerivL u) g 1 := by
  refine hasWeakLineDerivOn_iff_testFunction.mpr ⟨inferInstance,
    ((Lp.memLp (h1DerivL u)).locallyIntegrable (by norm_num)).locallyIntegrableOn _,
    hg.locallyIntegrable.locallyIntegrableOn _, fun φ ↦ ?_⟩
  have h1 (x : ℝ) : lineDeriv ℝ (φ : ℝ → ℝ) x 1 = deriv (φ : ℝ → ℝ) x := by
    rw [(φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv, fderiv_apply_one_eq_deriv]
  simp_rw [smul_eq_mul, h1]; exact htest φ

private lemma exists_c1_weakDeriv_of_hasWeakLineDerivOn (u : W1p (volume : Measure ℝ) ⊤ 2)
    {g : ℝ → ℝ} (hg : Continuous g)
    (hw : HasWeakLineDerivOn (volume : Measure ℝ) ⊤ (h1DerivL u) g 1) :
    ∃ w : ℝ → ℝ, ContDiff ℝ 1 w ∧ deriv w = g ∧ (h1DerivL u : ℝ → ℝ) =ᵐ[volume] w := by
  obtain ⟨c, hc⟩ := hw.exists_ae_eq_add_intervalIntegral_top 0
  let w : ℝ → ℝ := fun t ↦ c + ∫ s in (0 : ℝ)..t, g s
  have hw_deriv (x : ℝ) : HasDerivAt w (g x) x :=
    (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 x)
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).const_add c
  have hdw : deriv w = g := funext fun x ↦ (hw_deriv x).deriv
  exact ⟨w, contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hw_deriv x).differentiableAt,
    by rwa [hdw]⟩, hdw, hc⟩

/-- Weak-to-classical `C²` regularity for `u ∈ H¹(ℝ)` from `HasWeakLineDerivOn` of `h1DerivL u`
against continuous `g`. -/
theorem contDiff_two_h1ContCLM_of_hasWeakLineDerivOn (u : W1p (volume : Measure ℝ) ⊤ 2)
    {g : ℝ → ℝ} (hg : Continuous g)
    (hw : HasWeakLineDerivOn (volume : Measure ℝ) ⊤ (h1DerivL u) g 1) :
    ContDiff ℝ 2 (h1ContCLM u) := by
  obtain ⟨w, hw_c1, _, hc⟩ := exists_c1_weakDeriv_of_hasWeakLineDerivOn u hg hw
  rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_h1ContCLM_of_ae_eq u hw_c1.continuous hc x).differentiableAt,
    by simp, ?_⟩
  rwa [deriv_h1ContCLM_of_ae_eq u hw_c1.continuous hc]

/-- Second derivative `iteratedDeriv 2 (h1ContCLM u) = g` from `HasWeakLineDerivOn`. -/
theorem iteratedDeriv_two_h1ContCLM_of_hasWeakLineDerivOn (u : W1p (volume : Measure ℝ) ⊤ 2)
    {g : ℝ → ℝ} (hg : Continuous g)
    (hw : HasWeakLineDerivOn (volume : Measure ℝ) ⊤ (h1DerivL u) g 1) :
    iteratedDeriv 2 (h1ContCLM u) = g := by
  obtain ⟨w, hw_c1, hdw, hc⟩ := exists_c1_weakDeriv_of_hasWeakLineDerivOn u hg hw
  ext x; rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_h1ContCLM_of_ae_eq u hw_c1.continuous hc]
  exact congrFun hdw x

/-- Weak-to-classical `C²` regularity for `u ∈ H¹(ℝ)` from test-function second derivative. -/
theorem contDiff_two_h1ContCLM_of_weakSecondDeriv (u : W1p (volume : Measure ℝ) ⊤ 2)
    {g : ℝ → ℝ} (hg : Continuous g)
    (htest : ∀ φ : 𝓓((⊤ : Opens ℝ), ℝ),
      ∫ x, deriv (φ : ℝ → ℝ) x * h1DerivL u x = -∫ x, (φ : ℝ → ℝ) x * g x) :
    ContDiff ℝ 2 (h1ContCLM u) :=
  contDiff_two_h1ContCLM_of_hasWeakLineDerivOn u hg
    (hasWeakLineDerivOn_h1DerivL_of_integral_testFunction u hg htest)

/-- Second derivative `iteratedDeriv 2 (h1ContCLM u) = g` from test-function second derivative. -/
theorem iteratedDeriv_two_h1ContCLM_of_weakSecondDeriv (u : W1p (volume : Measure ℝ) ⊤ 2)
    {g : ℝ → ℝ} (hg : Continuous g)
    (htest : ∀ φ : 𝓓((⊤ : Opens ℝ), ℝ),
      ∫ x, deriv (φ : ℝ → ℝ) x * h1DerivL u x = -∫ x, (φ : ℝ → ℝ) x * g x) :
    iteratedDeriv 2 (h1ContCLM u) = g :=
  iteratedDeriv_two_h1ContCLM_of_hasWeakLineDerivOn u hg
    (hasWeakLineDerivOn_h1DerivL_of_integral_testFunction u hg htest)

private lemma contDiff_nat_add_two_of_iteratedDeriv_two_eq {u G b : ℝ → ℝ} {m : ℕ}
    (hu : ContDiff ℝ 2 u) (hG : ContDiff ℝ (m : ℕ∞ω) G) (hb : ContDiff ℝ (m : ℕ∞ω) b)
    (hode : ∀ x, iteratedDeriv 2 u x = G (u x) - b x) : ContDiff ℝ ((m + 2 : ℕ) : ℕ∞ω) u := by
  induction m with
  | zero => simpa using hu
  | succ k ih =>
    have hle : (k : ℕ∞ω) ≤ ((k + 1 : ℕ) : ℕ∞ω) := Nat.cast_le.mpr (Nat.le_succ k)
    have huk1 := (ih (hG.of_le hle) (hb.of_le hle)).of_le (Nat.cast_le.mpr (Nat.le_succ (k + 1)))
    have hcomp : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞ω) (deriv (deriv u)) := by
      have heq : deriv (deriv u) = fun x ↦ G (u x) - b x := funext fun x ↦ by
        have h2 : deriv (deriv u) x = iteratedDeriv 2 u x := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
        rw [h2, hode x]
      rw [heq]; exact (hG.comp huk1).sub hb
    have hdu1 : Differentiable ℝ (deriv u) := by
      simpa only [iteratedDeriv_one] using hu.differentiable_iteratedDeriv 1 (by norm_num)
    have hdu_cd : ContDiff ℝ ((k + 2 : ℕ) : ℕ∞ω) (deriv u) := by
      rw [show ((k + 2 : ℕ) : ℕ∞ω) = ((k + 1 : ℕ) : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv]
      exact ⟨hdu1, by simp, hcomp⟩
    rw [show ((k + 1 + 2 : ℕ) : ℕ∞ω) = ((k + 2 : ℕ) : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv]
    exact ⟨(hu.of_le one_le_two).differentiable one_ne_zero, by simp, hdu_cd⟩

/-- **General 1D ODE smoothness bootstrap**: if `u ∈ C²(ℝ)` satisfies
`u''(x) = G(u(x)) - b(x)` everywhere with `G, b ∈ C^n(ℝ)` (`n : ℕ∞`, including `n = ∞`), then
`u ∈ C^n(ℝ)`. -/
theorem contDiff_of_iteratedDeriv_two_eq {u G b : ℝ → ℝ} {n : ℕ∞}
    (hu : ContDiff ℝ 2 u) (hG : ContDiff ℝ (n : ℕ∞ω) G) (hb : ContDiff ℝ (n : ℕ∞ω) b)
    (hode : ∀ x, iteratedDeriv 2 u x = G (u x) - b x) :
    ContDiff ℝ (n : ℕ∞ω) u := by
  cases n with
  | top =>
    rw [contDiff_infty]
    intro m
    exact (contDiff_nat_add_two_of_iteratedDeriv_two_eq hu
      (hG.of_le (WithTop.coe_le_coe.mpr le_top)) (hb.of_le (WithTop.coe_le_coe.mpr le_top))
      hode).of_le (Nat.cast_le.mpr (Nat.le_add_right m 2))
  | coe m =>
    exact (contDiff_nat_add_two_of_iteratedDeriv_two_eq hu hG hb hode).of_le
      (Nat.cast_le.mpr (Nat.le_add_right m 2))

/-- Smooth (`C^∞`) specialization of the 1D ODE bootstrap. -/
theorem contDiff_infty_of_iteratedDeriv_two_eq {u G b : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hG : ContDiff ℝ ∞ G) (hb : ContDiff ℝ ∞ b)
    (hode : ∀ x, iteratedDeriv 2 u x = G (u x) - b x) :
    ContDiff ℝ ∞ u :=
  contDiff_of_iteratedDeriv_two_eq hu hG hb hode

/-! ### Section 3: Bounded and compact multiplication operators -/

/-- Bounded pointwise multiplication operator `f ↦ a * f` on `L²(ℝ)` for `a ∈ C_b(ℝ, ℝ)`. -/
@[expose] def mulLpL2OfBoundedContinuous (a : ℝ →ᵇ ℝ) :
    Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  TauCeti.mulBoundedContLpCLM a

/-- Definitional expansion of `mulLpL2OfBoundedContinuous`. -/
theorem mulLpL2OfBoundedContinuous_def (a : ℝ →ᵇ ℝ) :
    mulLpL2OfBoundedContinuous a =
      lpInftyMulL2 (BoundedContinuousFunction.toLpTop (volume : Measure ℝ) ℝ a) := by
  refine ContinuousLinearMap.ext fun f ↦ Lp.ext ?_
  filter_upwards [TauCeti.mulBoundedContLpCLM_ae a f,
    lpInftyMulL2_ae (BoundedContinuousFunction.toLpTop (volume : Measure ℝ) ℝ a) f,
    BoundedContinuousFunction.coeFn_toLpTop (volume : Measure ℝ) (𝕜 := ℝ) a] with x h1 h2 h3
  dsimp only [mulLpL2OfBoundedContinuous]
  rw [h1, h2, h3]

/-- Pointwise almost-everywhere product formula for `mulLpL2OfBoundedContinuous`. -/
theorem mulLpL2OfBoundedContinuous_ae (a : ℝ →ᵇ ℝ) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    (mulLpL2OfBoundedContinuous a f : ℝ → ℝ) =ᵐ[volume] fun x ↦ a x * f x :=
  TauCeti.mulBoundedContLpCLM_ae a f

/-- Pointwise `L²` norm bound `‖mulLpL2OfBoundedContinuous a f‖ ≤ ‖a‖ * ‖f‖`. -/
theorem norm_mulLpL2OfBoundedContinuous_apply_le (a : ℝ →ᵇ ℝ)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖mulLpL2OfBoundedContinuous a f‖ ≤ ‖a‖ * ‖f‖ :=
  TauCeti.norm_mulBoundedContLpCLM_apply_le a f

/-- Operator norm bound `‖mulLpL2OfBoundedContinuous a‖ ≤ ‖a‖`. -/
theorem norm_mulLpL2OfBoundedContinuous_le (a : ℝ →ᵇ ℝ) :
    ‖mulLpL2OfBoundedContinuous a‖ ≤ ‖a‖ :=
  TauCeti.opNorm_mulBoundedContLpCLM_le a

@[simp, grind =] theorem mulLpL2OfBoundedContinuous_zero :
    mulLpL2OfBoundedContinuous (0 : ℝ →ᵇ ℝ) = 0 :=
  TauCeti.mulBoundedContLpCLM_zero

@[simp, grind =] theorem mulLpL2OfBoundedContinuous_const (c : ℝ) :
    mulLpL2OfBoundedContinuous (BoundedContinuousFunction.const ℝ c) =
      c • ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume : Measure ℝ)) :=
  TauCeti.mulBoundedContLpCLM_const c

@[simp, grind =] theorem mulLpL2OfBoundedContinuous_add (a b : ℝ →ᵇ ℝ) :
    mulLpL2OfBoundedContinuous (a + b) =
      mulLpL2OfBoundedContinuous a + mulLpL2OfBoundedContinuous b :=
  TauCeti.mulBoundedContLpCLM_add a b

@[simp, grind =] theorem mulLpL2OfBoundedContinuous_neg (a : ℝ →ᵇ ℝ) :
    mulLpL2OfBoundedContinuous (-a) = -mulLpL2OfBoundedContinuous a :=
  TauCeti.mulBoundedContLpCLM_neg a

@[simp, grind =] theorem mulLpL2OfBoundedContinuous_sub (a b : ℝ →ᵇ ℝ) :
    mulLpL2OfBoundedContinuous (a - b) =
      mulLpL2OfBoundedContinuous a - mulLpL2OfBoundedContinuous b :=
  TauCeti.mulBoundedContLpCLM_sub a b

@[simp, grind =] theorem mulLpL2OfBoundedContinuous_smul (c : ℝ) (a : ℝ →ᵇ ℝ) :
    mulLpL2OfBoundedContinuous (c • a) = c • mulLpL2OfBoundedContinuous a :=
  TauCeti.mulBoundedContLpCLM_smul c a

section CompactSupportPotentials

variable {V : ℝ → ℝ} (hV : Continuous V) (hVsupp : HasCompactSupport V)

/-- Bundle a continuous compactly supported function `V : ℝ → ℝ` into `ℝ →ᵇ ℝ`. -/
def boundedContinuousOfHasCompactSupport : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup V hV
    (Classical.choose (hV.bounded_above_of_compact_support hVsupp))
    (Classical.choose_spec (hV.bounded_above_of_compact_support hVsupp))

@[simp, grind =] theorem boundedContinuousOfHasCompactSupport_apply (x : ℝ) :
    boundedContinuousOfHasCompactSupport hV hVsupp x = V x := (rfl)

/-- Multiplication by a continuous compactly supported potential `V` as a CLM `H¹(ℝ) →L[ℝ] L²(ℝ)`.
-/
def mulH1ToL2OfCompactSupport : W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  (mulLpL2OfBoundedContinuous (boundedContinuousOfHasCompactSupport hV hVsupp)).comp h1ValueL

/-- Definitional expansion of `mulH1ToL2OfCompactSupport`. -/
theorem mulH1ToL2OfCompactSupport_def :
    mulH1ToL2OfCompactSupport hV hVsupp =
      (mulLpL2OfBoundedContinuous (boundedContinuousOfHasCompactSupport hV hVsupp)).comp
        h1ValueL := (rfl)

/-- Pointwise almost-everywhere product formula for `mulH1ToL2OfCompactSupport`. -/
theorem mulH1ToL2OfCompactSupport_ae (u : W1p (volume : Measure ℝ) ⊤ 2) :
    (mulH1ToL2OfCompactSupport hV hVsupp u : ℝ → ℝ) =ᵐ[volume] fun x ↦ V x * h1ValueL u x := by
  rw [mulH1ToL2OfCompactSupport_def, comp_apply]
  filter_upwards [mulLpL2OfBoundedContinuous_ae
    (boundedContinuousOfHasCompactSupport hV hVsupp) (h1ValueL u)] with x hx
  simpa only [boundedContinuousOfHasCompactSupport_apply] using hx

/-- **Compactness of multiplication by a compactly supported potential on `H¹(ℝ)`** via local
Rellich–Kondrachov compactness on `(-R, R)` containing `tsupport V`. -/
theorem isCompactOperator_mulH1ToL2OfCompactSupport :
    IsCompactOperator (mulH1ToL2OfCompactSupport hV hVsupp) := by
  obtain ⟨R₀, hR₀⟩ := hVsupp.isCompact.isBounded.subset_ball (0 : ℝ)
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := zero_lt_one.trans_le (le_max_right R₀ 1)
  have hts : tsupport V ⊆ Ioo (-R) R := fun x hx ↦ abs_lt.mp <| by
    simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using
      (hR₀ hx).trans_le (le_max_left R₀ 1)
  let I : Opens ℝ := ⟨Ioo (-R) R, isOpen_Ioo⟩
  have hIc : IsCompact (closure (I : Set ℝ)) := by
    change IsCompact (closure (Ioo (-R) R)); rw [closure_Ioo (by linarith)]; exact isCompact_Icc
  let valRes : W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ]
      Lp ℝ 2 ((volume : Measure ℝ).restrict (Ioo (-R) R)) :=
    (W1p.value (mu := (volume : Measure ℝ)) (Omega := I) (p := 2)).comp
      (W1p.restrictL (le_top : I ≤ ⊤))
  have hcomp_res : IsCompactOperator valRes :=
    W1p.isCompactOperator_value_restrictL hIc (subset_univ _)
  let castUniv : Lp ℝ 2 ((volume : Measure ℝ).restrict (univ : Set ℝ)) →L[ℝ]
      Lp ℝ 2 (volume : Measure ℝ) :=
    (castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2)
      Measure.restrict_univ).toLinearIsometry.toContinuousLinearMap
  let extLi : Lp ℝ 2 ((volume : Measure ℝ).restrict (Ioo (-R) R)) →ₗᵢ[ℝ]
      Lp ℝ 2 ((volume : Measure ℝ).restrict (univ : Set ℝ)) :=
    extendByZeroLpₗᵢ ℝ (volume : Measure ℝ) (p := 2) measurableSet_Ioo.nullMeasurableSet
      (subset_univ _)
  let extZero := extLi.toContinuousLinearMap
  let M : W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
    (mulLpL2OfBoundedContinuous (boundedContinuousOfHasCompactSupport hV hVsupp)).comp
      (castUniv.comp (extZero.comp valRes))
  have hM_eq : mulH1ToL2OfCompactSupport hV hVsupp = M := by
    refine ContinuousLinearMap.ext fun u ↦ Lp.ext ?_
    have hcast : (castUniv (extZero (valRes u)) : ℝ → ℝ) =ᵐ[volume] extZero (valRes u) :=
      Eventually.of_forall fun x ↦ coeFn_castLpₗᵢ Measure.restrict_univ _ x
    have hext : (extZero (valRes u) : ℝ → ℝ) =ᵐ[volume]
        (Ioo (-R) R).indicator (valRes u : ℝ → ℝ) := by
      change (extLi (valRes u) : ℝ → ℝ) =ᵐ[volume] _
      simpa only [Measure.restrict_univ] using coeFn_extendByZeroLpₗᵢ ℝ
        (μ := (volume : Measure ℝ)) (p := 2) measurableSet_Ioo.nullMeasurableSet
        (subset_univ _) (valRes u)
    filter_upwards [mulH1ToL2OfCompactSupport_ae hV hVsupp u,
      mulLpL2OfBoundedContinuous_ae (boundedContinuousOfHasCompactSupport hV hVsupp)
        (castUniv (extZero (valRes u))), hcast, hext,
      (ae_restrict_iff' measurableSet_Ioo).mp
        (W1p.value_restrictL_ae (le_top : I ≤ ⊤) u)] with x hm1 hm2 hcx hexx hrx
    change (mulH1ToL2OfCompactSupport hV hVsupp u : ℝ → ℝ) x =
      (mulLpL2OfBoundedContinuous (boundedContinuousOfHasCompactSupport hV hVsupp)
        (castUniv (extZero (valRes u))) : ℝ → ℝ) x
    rw [hm1, hm2, boundedContinuousOfHasCompactSupport_apply, hcx, hexx]
    by_cases hxI : x ∈ Ioo (-R) R
    · rw [indicator_of_mem hxI]
      have hval : (valRes u : ℝ → ℝ) x = h1ValueL u x := by
        dsimp only [valRes, comp_apply]; rw [hrx hxI, coeFn_h1ValueL]
      rw [hval]
    · have hV0 : V x = 0 := image_eq_zero_of_notMem_tsupport fun hxt ↦ hxI (hts hxt)
      simp [hV0]
  rw [hM_eq]
  exact ((hcomp_res.clm_comp extZero).clm_comp castUniv).clm_comp
    (mulLpL2OfBoundedContinuous (boundedContinuousOfHasCompactSupport hV hVsupp))

/-- Multiplication by a continuous compactly supported potential `V` as a CLM `H²(ℝ) →L[ℝ] L²(ℝ)`.
-/
def mulH2ToL2OfCompactSupport : Wkp (volume : Measure ℝ) ⊤ 2 2 →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  (mulH1ToL2OfCompactSupport hV hVsupp).comp h2ToH1L

/-- Definitional expansion of `mulH2ToL2OfCompactSupport`. -/
theorem mulH2ToL2OfCompactSupport_def :
    mulH2ToL2OfCompactSupport hV hVsupp =
      (mulH1ToL2OfCompactSupport hV hVsupp).comp h2ToH1L := (rfl)

/-- Pointwise almost-everywhere product formula for `mulH2ToL2OfCompactSupport`. -/
theorem mulH2ToL2OfCompactSupport_ae (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    (mulH2ToL2OfCompactSupport hV hVsupp u : ℝ → ℝ) =ᵐ[volume] fun x ↦ V x * h2ValueL u x := by
  rw [mulH2ToL2OfCompactSupport_def, comp_apply, h2ValueL_apply]
  exact mulH1ToL2OfCompactSupport_ae hV hVsupp (h2ToH1L u)

/-- **Compactness of multiplication by a compactly supported potential on `H²(ℝ)`**. -/
theorem isCompactOperator_mulH2ToL2OfCompactSupport :
    IsCompactOperator (mulH2ToL2OfCompactSupport hV hVsupp) :=
  (isCompactOperator_mulH1ToL2OfCompactSupport hV hVsupp).comp_clm h2ToH1L

end CompactSupportPotentials

/-! ### Section 4: Fredholmness and invertibility of `ξ ↦ ξ'' - a ξ` -/

/-- Constant-coefficient elliptic operator `u ↦ u'' - c u : H²(ℝ) →L[ℝ] L²(ℝ)`. -/
def linEllipticConstCLM (c : ℝ) :
    Wkp (volume : Measure ℝ) ⊤ 2 2 →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  h2SecondDerivL - c • h2ValueL

/-- Definitional expansion of `linEllipticConstCLM`. -/
theorem linEllipticConstCLM_def (c : ℝ) :
    linEllipticConstCLM c = h2SecondDerivL - c • h2ValueL := (rfl)

@[grind =] theorem linEllipticConstCLM_apply (c : ℝ)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    linEllipticConstCLM c u = h2SecondDerivL u - c • h2ValueL u := (rfl)

/-- Bijectivity of `linEllipticConstCLM c : H²(ℝ) → L²(ℝ)` for every `c > 0`. -/
theorem linEllipticConstCLM_bijective {c : ℝ} (hc : 0 < c) :
    Function.Bijective (linEllipticConstCLM c) := by
  have heq : (linEllipticConstCLM c : Wkp (volume : Measure ℝ) ⊤ 2 2 → _) =
      fun u ↦ -(-h2SecondDerivL u + c • h2ValueL u) := by
    funext u; rw [linEllipticConstCLM_apply]; abel
  rw [heq]; exact (Equiv.neg _).bijective.comp (bijective_realLineNegLaplacian_add_smul hc)

/-- Constant-coefficient elliptic isomorphism `u ↦ u'' - c u : H²(ℝ) ≃L[ℝ] L²(ℝ)` for `c > 0`. -/
def linEllipticConstCLE (c : ℝ) (hc : 0 < c) :
    Wkp (volume : Measure ℝ) ⊤ 2 2 ≃L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  ContinuousLinearEquiv.ofBijective (linEllipticConstCLM c)
    (LinearMap.ker_eq_bot.mpr (linEllipticConstCLM_bijective hc).1)
    (LinearMap.range_eq_top.mpr (linEllipticConstCLM_bijective hc).2)

@[grind =] theorem coe_linEllipticConstCLE (c : ℝ) (hc : 0 < c) :
    (linEllipticConstCLE c hc : Wkp (volume : Measure ℝ) ⊤ 2 2 →L[ℝ]
      Lp ℝ 2 (volume : Measure ℝ)) = linEllipticConstCLM c := (rfl)

/-- Evaluation formula for `linEllipticConstCLE`. -/
theorem linEllipticConstCLE_apply (c : ℝ) (hc : 0 < c) (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    linEllipticConstCLE c hc u = linEllipticConstCLM c u := (rfl)

/-- `linEllipticConstCLM c` is Fredholm whenever `c > 0`. -/
theorem isFredholm_linEllipticConstCLM {c : ℝ} (hc : 0 < c) :
    IsFredholm (linEllipticConstCLM c) := (linEllipticConstCLE c hc).isFredholm

/-- `linEllipticConstCLM c` has Fredholm index `0` whenever `c > 0`. -/
theorem index_linEllipticConstCLM {c : ℝ} (hc : 0 < c) :
    index (linEllipticConstCLM c) = 0 :=
  index_eq_zero_of_bijective _ (linEllipticConstCLM_bijective hc)

/-- Schrödinger-type linear elliptic operator `u ↦ u'' - a u : H²(ℝ) →L[ℝ] L²(ℝ)`. -/
def schrodingerOpCLM (a : ℝ →ᵇ ℝ) :
    Wkp (volume : Measure ℝ) ⊤ 2 2 →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  h2SecondDerivL - (mulLpL2OfBoundedContinuous a).comp h2ValueL

/-- Definitional expansion of `schrodingerOpCLM`. -/
theorem schrodingerOpCLM_def (a : ℝ →ᵇ ℝ) :
    schrodingerOpCLM a = h2SecondDerivL - (mulLpL2OfBoundedContinuous a).comp h2ValueL := (rfl)

@[grind =] theorem schrodingerOpCLM_apply (a : ℝ →ᵇ ℝ)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    schrodingerOpCLM a u = h2SecondDerivL u - mulLpL2OfBoundedContinuous a (h2ValueL u) := (rfl)

/-- Pointwise almost-everywhere action of `schrodingerOpCLM a`. -/
theorem schrodingerOpCLM_ae (a : ℝ →ᵇ ℝ) (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    (schrodingerOpCLM a u : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ h2SecondDerivL u x - a x * h2ValueL u x := by
  rw [schrodingerOpCLM_apply]
  filter_upwards [Lp.coeFn_sub (h2SecondDerivL u) (mulLpL2OfBoundedContinuous a (h2ValueL u)),
    mulLpL2OfBoundedContinuous_ae a (h2ValueL u)] with x hs hm
  rw [hs, Pi.sub_apply, hm]

@[simp, grind =] theorem schrodingerOpCLM_const (c : ℝ) :
    schrodingerOpCLM (BoundedContinuousFunction.const ℝ c) = linEllipticConstCLM c := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  rw [schrodingerOpCLM_apply, linEllipticConstCLM_apply, mulLpL2OfBoundedContinuous_const]
  rfl

private theorem isFredholm_and_index_schrodingerOpCLM {a : ℝ →ᵇ ℝ} {c : ℝ} (hc : 0 < c)
    (htop : Tendsto a atTop (𝓝 c)) (hbot : Tendsto a atBot (𝓝 c)) :
    IsFredholm (schrodingerOpCLM a) ∧ index (schrodingerOpCLM a) = 0 := by
  have hT₀ : IsFredholm (linEllipticConstCLM c) := isFredholm_linEllipticConstCLM hc
  obtain ⟨ε, hε, hball⟩ := hT₀.exists_pos_isFredholm_and_index_eq_of_norm_sub_lt
  obtain ⟨Rtop, hRtop⟩ :=
    eventually_atTop.mp (htop.eventually (Metric.ball_mem_nhds c (half_pos hε)))
  obtain ⟨Rbot, hRbot⟩ :=
    eventually_atBot.mp (hbot.eventually (Metric.ball_mem_nhds c (half_pos hε)))
  let R : ℝ := max (max Rtop (-Rbot)) 1
  have hR_bound : ∀ x : ℝ, R ≤ |x| → |a x - c| < ε / 2 := fun x hx ↦ by
    rcases le_abs.mp hx with hpos | hneg
    · simpa only [Metric.mem_ball, Real.dist_eq] using
        hRtop x (((le_max_left Rtop (-Rbot)).trans (le_max_left _ 1)).trans hpos)
    · simpa only [Metric.mem_ball, Real.dist_eq] using hRbot x (by
        linarith [(le_max_right Rtop (-Rbot)).trans (le_max_left (max Rtop (-Rbot)) 1)])
  obtain ⟨χ, hχ_smooth, hχ_range, hχ_one, hχ_cpt, _⟩ :=
    (isCompact_Icc (a := -R) (b := R)).exists_contDiff_cutoff isOpen_univ (subset_univ _)
  have htail (x : ℝ) : |(1 - χ x) * (a x - c)| ≤ ε / 2 := by
    have hχ_Icc : χ x ∈ Icc (0 : ℝ) 1 := hχ_range (mem_range_self x)
    by_cases hx : R ≤ |x|
    · have h1χ : |1 - χ x| ≤ 1 := by
        rw [abs_of_nonneg (sub_nonneg.mpr hχ_Icc.2)]; linarith [hχ_Icc.1]
      rw [abs_mul]
      exact (mul_le_mul h1χ (hR_bound x hx).le (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    · have hχ1 : χ x = 1 := interior_subset (hχ_one (abs_le.mp (not_le.mp hx).le))
      simp [hχ1, (half_pos hε).le]
  let V : ℝ → ℝ := fun x ↦ χ x * (a x - c)
  have hV_cont : Continuous V := hχ_smooth.continuous.mul (a.continuous.sub continuous_const)
  have hV_supp : HasCompactSupport V := hχ_cpt.mul_right
  let b : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ c + (1 - χ x) * (a x - c))
    (continuous_const.add ((continuous_const.sub hχ_smooth.continuous).mul
      (a.continuous.sub continuous_const)))
    (|c| + ε / 2) fun x ↦ by
      rw [Real.norm_eq_abs]; linarith [abs_add_le c ((1 - χ x) * (a x - c)), htail x]
  have hb_sub : ‖b - BoundedContinuousFunction.const ℝ c‖ ≤ ε / 2 :=
    (BoundedContinuousFunction.norm_le (half_pos hε).le).mpr fun x ↦ by
      change |(c + (1 - χ x) * (a x - c)) - c| ≤ ε / 2
      rw [add_sub_cancel_left]; exact htail x
  have hS_norm : ‖schrodingerOpCLM b - linEllipticConstCLM c‖ < ε := by
    have hdiff : schrodingerOpCLM b - linEllipticConstCLM c =
        -((mulLpL2OfBoundedContinuous (b - BoundedContinuousFunction.const ℝ c)).comp
          h2ValueL) := by
      rw [← schrodingerOpCLM_const c]
      refine ContinuousLinearMap.ext fun u ↦ ?_
      simp only [sub_apply, neg_apply, comp_apply, mulLpL2OfBoundedContinuous_sub]
      change h2SecondDerivL u - mulLpL2OfBoundedContinuous b (h2ValueL u) -
          (h2SecondDerivL u -
            mulLpL2OfBoundedContinuous (BoundedContinuousFunction.const ℝ c) (h2ValueL u)) = _
      abel
    rw [hdiff, norm_neg]
    have h2le : ‖(h2ValueL : Wkp (volume : Measure ℝ) ⊤ 2 2 →L[ℝ]
        Lp ℝ 2 (volume : Measure ℝ))‖ ≤ 1 :=
      opNorm_le_bound _ zero_le_one fun u ↦ by simpa only [one_mul] using norm_h2ValueL_le u
    exact ((opNorm_comp_le _ _).trans
      (mul_le_mul ((norm_mulLpL2OfBoundedContinuous_le _).trans hb_sub) h2le
        (norm_nonneg _) (half_pos hε).le)).trans_lt (by linarith)
  obtain ⟨hS_fred, hS_idx⟩ := hball (schrodingerOpCLM b) hS_norm
  have hsplit : schrodingerOpCLM a =
      schrodingerOpCLM b + (-mulH2ToL2OfCompactSupport hV_cont hV_supp) := by
    refine ContinuousLinearMap.ext fun u ↦ Lp.ext ?_
    filter_upwards [schrodingerOpCLM_ae a u,
      Lp.coeFn_add (schrodingerOpCLM b u) ((-mulH2ToL2OfCompactSupport hV_cont hV_supp) u),
      schrodingerOpCLM_ae b u,
      Lp.coeFn_neg (mulH2ToL2OfCompactSupport hV_cont hV_supp u),
      mulH2ToL2OfCompactSupport_ae hV_cont hV_supp u] with x ha hadd hb hneg hVae
    simp only [add_apply, neg_apply] at hadd ⊢
    rw [ha, hadd, Pi.add_apply, hb, hneg, Pi.neg_apply, hVae]
    change h2SecondDerivL u x - a x * h2ValueL u x =
      h2SecondDerivL u x - (c + (1 - χ x) * (a x - c)) * h2ValueL u x +
        -(χ x * (a x - c) * h2ValueL u x)
    ring
  have hK : IsCompactOperator (-mulH2ToL2OfCompactSupport hV_cont hV_supp) := by
    simpa only [FunLike.coe_neg] using
      (isCompactOperator_mulH2ToL2OfCompactSupport hV_cont hV_supp).neg
  rw [hsplit]
  refine ⟨hS_fred.add_of_isCompactOperator hK, ?_⟩
  rw [index_add_of_isCompactOperator hS_fred hK, hS_idx, index_linEllipticConstCLM hc]

/-- **Fredholmness of `schrodingerOpCLM a`** when `a → c > 0` at `±∞`. -/
theorem isFredholm_schrodingerOpCLM {a : ℝ →ᵇ ℝ} {c : ℝ} (hc : 0 < c)
    (htop : Tendsto a atTop (𝓝 c)) (hbot : Tendsto a atBot (𝓝 c)) :
    IsFredholm (schrodingerOpCLM a) :=
  (isFredholm_and_index_schrodingerOpCLM hc htop hbot).1

/-- **Zero Fredholm index for `schrodingerOpCLM a`** when `a → c > 0` at `±∞`. -/
theorem index_schrodingerOpCLM_eq_zero {a : ℝ →ᵇ ℝ} {c : ℝ} (hc : 0 < c)
    (htop : Tendsto a atTop (𝓝 c)) (hbot : Tendsto a atBot (𝓝 c)) :
    index (schrodingerOpCLM a) = 0 :=
  (isFredholm_and_index_schrodingerOpCLM hc htop hbot).2

/-- Injectivity of `schrodingerOpCLM a` for any nonnegative bounded continuous potential `a ≥ 0`.
-/
theorem injective_schrodingerOpCLM_of_nonneg {a : ℝ →ᵇ ℝ} (ha : ∀ s, 0 ≤ a s) :
    Function.Injective (schrodingerOpCLM a) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  have hinner : inner ℝ (schrodingerOpCLM a u) (h2ValueL u) = 0 := by rw [hu, inner_zero_left]
  rw [schrodingerOpCLM_apply, inner_sub_left, inner_h2SecondDerivL_self] at hinner
  have hmul_nonneg : 0 ≤ inner ℝ (mulLpL2OfBoundedContinuous a (h2ValueL u)) (h2ValueL u) := by
    rw [L2.inner_def]
    refine integral_nonneg_of_ae ?_
    filter_upwards [mulLpL2OfBoundedContinuous_ae a (h2ValueL u)] with x hx
    simp only [RCLike.inner_apply, conj_trivial, hx, Pi.zero_apply]
    nlinarith [ha x, sq_nonneg (h2ValueL u x)]
  have hderiv_zero : h1DerivL (h2ToH1L u) = 0 := by
    rw [← h2DerivL_apply]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg ‖h2DerivL u‖]))
  have hconst : ∀ x : ℝ, h2ContCLM u x = h2ContCLM u 0 := fun x ↦ by
    have hftc := h1ContCLM_sub_eq_integral_h1DerivL (h2ToH1L u) 0 x
    rw [hderiv_zero] at hftc
    have hint0 : ∫ t in (0 : ℝ)..x, (0 : Lp ℝ 2 (volume : Measure ℝ)) t = 0 :=
      (intervalIntegral.integral_congr_ae (by
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with t ht _; exact ht)).trans
        intervalIntegral.integral_zero
    rw [hint0] at hftc; exact sub_eq_zero.mp hftc
  have h0 : h2ContCLM u 0 = 0 := tendsto_nhds_unique tendsto_const_nhds
    ((tendsto_h2ContCLM_atTop u).congr fun x ↦ hconst x)
  exact h2ContCLM_injective <| BoundedContinuousFunction.ext fun x ↦ by
    rw [hconst x, h0, map_zero, FunLike.coe_zero, Pi.zero_apply]

/-- Injectivity of `schrodingerOpCLM a` for any strictly positive bounded continuous potential. -/
theorem injective_schrodingerOpCLM_of_pos {a : ℝ →ᵇ ℝ} (ha : ∀ s, 0 < a s) :
    Function.Injective (schrodingerOpCLM a) :=
  injective_schrodingerOpCLM_of_nonneg fun s ↦ (ha s).le

/-- Bijectivity of `schrodingerOpCLM a : H²(ℝ) → L²(ℝ)` when `a → c > 0` at `±∞` and `a > 0`. -/
theorem bijective_schrodingerOpCLM {a : ℝ →ᵇ ℝ} {c : ℝ} (hc : 0 < c)
    (htop : Tendsto a atTop (𝓝 c)) (hbot : Tendsto a atBot (𝓝 c)) (ha : ∀ s, 0 < a s) :
    Function.Bijective (schrodingerOpCLM a) := by
  have hfred := isFredholm_schrodingerOpCLM hc htop hbot
  have := hfred.finite_coker
  exact (schrodingerOpCLM a).bijective_of_injective_of_index_eq_zero
    (injective_schrodingerOpCLM_of_pos ha) (index_schrodingerOpCLM_eq_zero hc htop hbot)

/-- **Continuous linear equivalence `u ↦ u'' - a u : H²(ℝ) ≃L[ℝ] L²(ℝ)`** when `a → c > 0`
at `±∞` and `a > 0` everywhere. -/
def schrodingerOpCLE (a : ℝ →ᵇ ℝ) {c : ℝ} (hc : 0 < c)
    (htop : Tendsto a atTop (𝓝 c)) (hbot : Tendsto a atBot (𝓝 c)) (ha : ∀ s, 0 < a s) :
    Wkp (volume : Measure ℝ) ⊤ 2 2 ≃L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  ContinuousLinearEquiv.ofBijective (schrodingerOpCLM a)
    (LinearMap.ker_eq_bot.mpr (bijective_schrodingerOpCLM hc htop hbot ha).1)
    (LinearMap.range_eq_top.mpr (bijective_schrodingerOpCLM hc htop hbot ha).2)

@[grind =] theorem coe_schrodingerOpCLE (a : ℝ →ᵇ ℝ) {c : ℝ} (hc : 0 < c)
    (htop : Tendsto a atTop (𝓝 c)) (hbot : Tendsto a atBot (𝓝 c)) (ha : ∀ s, 0 < a s) :
    (schrodingerOpCLE a hc htop hbot ha : Wkp (volume : Measure ℝ) ⊤ 2 2 →L[ℝ]
      Lp ℝ 2 (volume : Measure ℝ)) = schrodingerOpCLM a := (rfl)

/-- Evaluation formula for `schrodingerOpCLE`. -/
theorem schrodingerOpCLE_apply (a : ℝ →ᵇ ℝ) {c : ℝ} (hc : 0 < c)
    (htop : Tendsto a atTop (𝓝 c)) (hbot : Tendsto a atBot (𝓝 c)) (ha : ∀ s, 0 < a s)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    schrodingerOpCLE a hc htop hbot ha u = schrodingerOpCLM a u := (rfl)

/-! ### Section 5: `C¹` Nemytskii composition operators on `H¹(ℝ)` and `H²(ℝ)` -/

private lemma exists_bound_continuous_Icc {g : ℝ → ℝ} (hg : Continuous g) (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc (-R) R, |g t| ≤ M := by
  by_cases hR : 0 ≤ R
  · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
    refine ⟨max M 0, le_max_right M 0, fun t ht ↦ ?_⟩
    have h := hM t ht; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left M 0)
  · exact ⟨0, le_rfl, fun t ht ↦ by linarith [ht.1, ht.2]⟩

private lemma exists_bound_deriv_Icc {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc (-R) R, |deriv F t| ≤ M :=
  exists_bound_continuous_Icc ((hF.of_le one_le_two).continuous_deriv le_rfl) R

private lemma exists_bound_iteratedDeriv_two_Icc {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (-R) R, |iteratedDeriv 2 F t| ≤ C :=
  exists_bound_continuous_Icc (hF.continuous_iteratedDeriv 2 le_rfl) R

private lemma abs_deriv_sub_le_of_contDiff_two {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {R C : ℝ}
    (hC : ∀ t ∈ Icc (-R) R, |iteratedDeriv 2 F t| ≤ C)
    {a b : ℝ} (ha : a ∈ Icc (-R) R) (hb : b ∈ Icc (-R) R) :
    |deriv F b - deriv F a| ≤ C * |b - a| := by
  have hF2 : Differentiable ℝ (deriv F) := by
    simpa only [iteratedDeriv_one] using hF.differentiable_iteratedDeriv 1 (by norm_num)
  have hmvt := (convex_Icc (-R) R).norm_image_sub_le_of_norm_deriv_le (fun s _ ↦ hF2 s)
    (fun s hs ↦ by
      have h2 : deriv (deriv F) s = iteratedDeriv 2 F s := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
      rw [Real.norm_eq_abs, h2]; exact hC s hs) ha hb
  simpa only [Real.norm_eq_abs] using hmvt

private lemma abs_taylor_rem_le_of_contDiff_two {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {R C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ t ∈ Icc (-R) R, |iteratedDeriv 2 F t| ≤ C)
    {a δ : ℝ} (ha : a ∈ Icc (-R) R) (had : a + δ ∈ Icc (-R) R) :
    |F (a + δ) - F a - deriv F a * δ| ≤ C * |δ| * |δ| := by
  have hF1 : Differentiable ℝ F := (hF.of_le one_le_two).differentiable one_ne_zero
  let g : ℝ → ℝ := fun t ↦ F t - deriv F a * (t - a)
  have hg_diff (t : ℝ) : DifferentiableAt ℝ g t :=
    (hF1 t).fun_sub (((hasDerivAt_id' t).sub_const a).const_mul (deriv F a)).differentiableAt
  have hg_deriv : ∀ t ∈ Icc (min a (a + δ)) (max a (a + δ)), ‖deriv g t‖ ≤ C * |δ| := fun t ht ↦ by
    have hg_eq : deriv g t = deriv F t - deriv F a := by
      have hd : HasDerivAt g (deriv F t - deriv F a) t := by
        convert (hF1 t).hasDerivAt.fun_sub
          (((hasDerivAt_id' t).sub_const a).const_mul (deriv F a)) using 1
        ring
      exact hd.deriv
    have ht_Icc : t ∈ Icc (-R) R :=
      ⟨(le_min ha.1 had.1).trans ht.1, ht.2.trans (max_le ha.2 had.2)⟩
    rw [hg_eq, Real.norm_eq_abs]
    refine (abs_deriv_sub_le_of_contDiff_two hF hC ha ht_Icc).trans
      (mul_le_mul_of_nonneg_left ?_ hC0)
    rcases le_total a (a + δ) with hle | hge
    · rw [min_eq_left hle, max_eq_right hle] at ht
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1), abs_of_nonneg (by linarith)]; linarith [ht.2]
    · rw [min_eq_right hge, max_eq_left hge] at ht
      rw [abs_of_nonpos (sub_nonpos.mpr ht.2), abs_of_nonpos (by linarith)]; linarith [ht.1]
  have hmvt_g := (convex_Icc (min a (a + δ)) (max a (a + δ))).norm_image_sub_le_of_norm_deriv_le
    (fun t _ ↦ hg_diff t) hg_deriv ⟨min_le_left _ _, le_max_left _ _⟩
    ⟨min_le_right _ _, le_max_right _ _⟩
  have hg_sub : g (a + δ) - g a = F (a + δ) - F a - deriv F a * δ := by dsimp only [g]; ring
  simpa only [Real.norm_eq_abs, hg_sub, add_sub_cancel_left] using hmvt_g

private lemma memLp_nemytskiiH1 {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) (hF0 : F 0 = 0)
    (u : W1p (volume : Measure ℝ) ⊤ 2) :
    MemLp (fun x ↦ F (h1ContCLM u x)) 2 (volume : Measure ℝ) := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_deriv_Icc hF ‖u‖
  have hF1 : Differentiable ℝ F := (hF.of_le one_le_two).differentiable one_ne_zero
  have hmem : MemLp (fun x ↦ M * h1ContCLM u x) 2 (volume : Measure ℝ) :=
    ((Lp.memLp (h1ValueL u)).ae_eq (h1ContCLM_ae_eq u).symm).const_mul M
  refine hmem.of_le (hF.continuous.comp (h1ContCLM u).continuous).aestronglyMeasurable ?_
  filter_upwards with x
  have hmvt := (convex_Icc (-‖u‖) ‖u‖).norm_image_sub_le_of_norm_deriv_le (fun t _ ↦ hF1 t)
    (fun t ht ↦ by simpa only [Real.norm_eq_abs] using hM t ht)
    ⟨neg_nonpos.mpr (norm_nonneg u), norm_nonneg u⟩ (abs_le.mp (abs_h1ContCLM_le_norm u x))
  rw [hF0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hM0] using hmvt

private lemma h1ContCLM_add_mem_Icc {u v : W1p (volume : Measure ℝ) ⊤ 2}
    (hv : ‖v - u‖ ≤ 1) (x : ℝ) : h1ContCLM v x ∈ Icc (-(‖u‖ + 1)) (‖u‖ + 1) := by
  have hv_norm : ‖v‖ ≤ ‖u‖ + 1 := by
    calc ‖v‖ = ‖u + (v - u)‖ := by rw [add_sub_cancel]
      _ ≤ ‖u‖ + ‖v - u‖ := norm_add_le _ _
      _ ≤ ‖u‖ + 1 := by linarith
  exact abs_le.mp ((abs_h1ContCLM_le_norm v x).trans hv_norm)

section Nemytskii

variable (F : ℝ → ℝ) (hF : ContDiff ℝ 2 F)

/-- Bounded continuous multiplier `x ↦ F'(u(x))` in `ℝ →ᵇ ℝ` for `u ∈ H¹(ℝ)` and `F ∈ C²(ℝ)`. -/
def nemytskiiDerivBCF (u : W1p (volume : Measure ℝ) ⊤ 2) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ deriv F (h1ContCLM u x))
    (((hF.of_le one_le_two).continuous_deriv le_rfl).comp (h1ContCLM u).continuous)
    (Classical.choose (exists_bound_deriv_Icc hF ‖u‖))
    (fun x ↦ by
      simpa only [Real.norm_eq_abs] using
        (Classical.choose_spec (exists_bound_deriv_Icc hF ‖u‖)).2 (h1ContCLM u x)
          (abs_le.mp (abs_h1ContCLM_le_norm u x)))

@[simp, grind =] theorem nemytskiiDerivBCF_apply (u : W1p (volume : Measure ℝ) ⊤ 2) (x : ℝ) :
    nemytskiiDerivBCF F hF u x = deriv F (h1ContCLM u x) := (rfl)

/-- Candidate Fréchet derivative `h ↦ F'(u) h : H¹(ℝ) →L[ℝ] L²(ℝ)` of `nemytskiiH1`. -/
def nemytskiiH1DerivCLM (u : W1p (volume : Measure ℝ) ⊤ 2) :
    W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  (mulLpL2OfBoundedContinuous (nemytskiiDerivBCF F hF u)).comp h1ValueL

/-- Definitional expansion of `nemytskiiH1DerivCLM`. -/
theorem nemytskiiH1DerivCLM_def (u : W1p (volume : Measure ℝ) ⊤ 2) :
    nemytskiiH1DerivCLM F hF u =
      (mulLpL2OfBoundedContinuous (nemytskiiDerivBCF F hF u)).comp h1ValueL := (rfl)

@[grind =] theorem nemytskiiH1DerivCLM_apply (u v : W1p (volume : Measure ℝ) ⊤ 2) :
    nemytskiiH1DerivCLM F hF u v =
      mulLpL2OfBoundedContinuous (nemytskiiDerivBCF F hF u) (h1ValueL v) := (rfl)

/-- Almost-everywhere formula for `nemytskiiH1DerivCLM F hF u v`. -/
theorem nemytskiiH1DerivCLM_ae (u v : W1p (volume : Measure ℝ) ⊤ 2) :
    (nemytskiiH1DerivCLM F hF u v : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ deriv F (h1ContCLM u x) * h1ValueL v x := by
  rw [nemytskiiH1DerivCLM_apply]
  filter_upwards [mulLpL2OfBoundedContinuous_ae (nemytskiiDerivBCF F hF u)
    (h1ValueL v)] with x hx
  simpa only [nemytskiiDerivBCF_apply] using hx

/-- Candidate Fréchet derivative `h ↦ F'(u) h : H²(ℝ) →L[ℝ] L²(ℝ)` of `nemytskiiH2`. -/
def nemytskiiH2DerivCLM (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    Wkp (volume : Measure ℝ) ⊤ 2 2 →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  (nemytskiiH1DerivCLM F hF (h2ToH1L u)).comp h2ToH1L

/-- Definitional expansion of `nemytskiiH2DerivCLM`. -/
theorem nemytskiiH2DerivCLM_def (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    nemytskiiH2DerivCLM F hF u = (nemytskiiH1DerivCLM F hF (h2ToH1L u)).comp h2ToH1L := (rfl)

@[grind =] theorem nemytskiiH2DerivCLM_apply (u v : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    nemytskiiH2DerivCLM F hF u v =
      mulLpL2OfBoundedContinuous (nemytskiiDerivBCF F hF (h2ToH1L u)) (h2ValueL v) := by
  rw [nemytskiiH2DerivCLM_def, comp_apply, nemytskiiH1DerivCLM_apply, h2ValueL_apply]

private lemma continuous_nemytskiiH1DerivCLM : Continuous (nemytskiiH1DerivCLM F hF) := by
  rw [Metric.continuous_iff]
  intro u ε hε
  obtain ⟨C, hC0, hC⟩ := exists_bound_iteratedDeriv_two_Icc hF (‖u‖ + 1)
  refine ⟨min 1 (ε / (C + 1)), lt_min zero_lt_one (div_pos hε (by positivity)), fun {v} hv ↦ ?_⟩
  rw [dist_eq_norm] at hv ⊢
  have hv1 : ‖v - u‖ ≤ 1 := hv.le.trans (min_le_left _ _)
  have hdiff : nemytskiiH1DerivCLM F hF v - nemytskiiH1DerivCLM F hF u =
      (mulLpL2OfBoundedContinuous (nemytskiiDerivBCF F hF v - nemytskiiDerivBCF F hF u)).comp
        h1ValueL := by
    refine ContinuousLinearMap.ext fun h ↦ ?_
    simp only [sub_apply, nemytskiiH1DerivCLM_apply, comp_apply, mulLpL2OfBoundedContinuous_sub]
  have hbcf : ‖nemytskiiDerivBCF F hF v - nemytskiiDerivBCF F hF u‖ ≤ C * ‖v - u‖ := by
    refine (BoundedContinuousFunction.norm_le (mul_nonneg hC0 (norm_nonneg _))).mpr fun x ↦ ?_
    change |deriv F (h1ContCLM v x) - deriv F (h1ContCLM u x)| ≤ C * ‖v - u‖
    have hu_mem : h1ContCLM u x ∈ Icc (-(‖u‖ + 1)) (‖u‖ + 1) :=
      abs_le.mp ((abs_h1ContCLM_le_norm u x).trans (by linarith))
    refine (abs_deriv_sub_le_of_contDiff_two hF hC hu_mem
      (h1ContCLM_add_mem_Icc hv1 x)).trans (mul_le_mul_of_nonneg_left ?_ hC0)
    rw [show h1ContCLM v x - h1ContCLM u x = h1ContCLM (v - u) x from
      (by rw [map_sub, sub_apply])]
    exact abs_h1ContCLM_le_norm (v - u) x
  have hh1 : ‖(h1ValueL : W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] Lp ℝ 2 (volume : Measure ℝ))‖ ≤ 1 :=
    opNorm_le_bound _ zero_le_one fun h ↦ by simpa only [one_mul] using norm_h1ValueL_le h
  have hlt : ‖v - u‖ < ε / (C + 1) := hv.trans_le (min_le_right _ _)
  calc ‖nemytskiiH1DerivCLM F hF v - nemytskiiH1DerivCLM F hF u‖
      ≤ ‖mulLpL2OfBoundedContinuous (nemytskiiDerivBCF F hF v - nemytskiiDerivBCF F hF u)‖ *
          ‖(h1ValueL : W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] Lp ℝ 2 (volume : Measure ℝ))‖ := by
        rw [hdiff]; exact opNorm_comp_le _ _
    _ ≤ (C * ‖v - u‖) * 1 := by
        gcongr; exact (norm_mulLpL2OfBoundedContinuous_le _).trans hbcf
    _ < (C + 1) * (ε / (C + 1)) := by nlinarith [norm_nonneg (v - u)]
    _ = ε := mul_div_cancel₀ ε (by positivity)

variable (hF0 : F 0 = 0)

/-- **Nemytskii composition operator on `H¹(ℝ)`**: `u ↦ F ∘ u : H¹(ℝ) → L²(ℝ)` for `F ∈ C²(ℝ)`
with `F 0 = 0`. -/
def nemytskiiH1 (u : W1p (volume : Measure ℝ) ⊤ 2) : Lp ℝ 2 (volume : Measure ℝ) :=
  (memLp_nemytskiiH1 hF hF0 u).toLp (fun x ↦ F (h1ContCLM u x))

/-- Almost-everywhere formula for `nemytskiiH1 F hF hF0 u` in terms of `h1ContCLM u`. -/
theorem nemytskiiH1_ae (u : W1p (volume : Measure ℝ) ⊤ 2) :
    (nemytskiiH1 F hF hF0 u : ℝ → ℝ) =ᵐ[volume] fun x ↦ F (h1ContCLM u x) :=
  (memLp_nemytskiiH1 hF hF0 u).coeFn_toLp

/-- Almost-everywhere formula for `nemytskiiH1 F hF hF0 u` in terms of `h1ValueL u`. -/
theorem nemytskiiH1_value_ae (u : W1p (volume : Measure ℝ) ⊤ 2) :
    (nemytskiiH1 F hF hF0 u : ℝ → ℝ) =ᵐ[volume] fun x ↦ F (h1ValueL u x) :=
  (nemytskiiH1_ae F hF hF0 u).trans ((h1ContCLM_ae_eq u).mono fun _ hx ↦ congrArg F hx)

@[simp, grind =] theorem nemytskiiH1_zero : nemytskiiH1 F hF hF0 0 = 0 := by
  refine Lp.ext ?_
  filter_upwards [nemytskiiH1_ae F hF hF0 0, Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x hx hz
  simpa only [map_zero, FunLike.coe_zero, Pi.zero_apply, hF0, hz] using hx

/-- **Fréchet differentiability of `nemytskiiH1`**: for `F ∈ C²(ℝ)` with `F 0 = 0`,
`nemytskiiH1 F hF hF0 : H¹(ℝ) → L²(ℝ)` has Fréchet derivative `nemytskiiH1DerivCLM F hF u`. -/
theorem hasFDerivAt_nemytskiiH1 (u : W1p (volume : Measure ℝ) ⊤ 2) :
    HasFDerivAt (nemytskiiH1 F hF hF0) (nemytskiiH1DerivCLM F hF u) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  obtain ⟨C, hC0, hC⟩ := exists_bound_iteratedDeriv_two_Icc hF (‖u‖ + 1)
  have hbound : ∀ h : W1p (volume : Measure ℝ) ⊤ 2, ‖h‖ ≤ 1 →
      ‖nemytskiiH1 F hF hF0 (u + h) - nemytskiiH1 F hF hF0 u - nemytskiiH1DerivCLM F hF u h‖ ≤
        C * ‖h‖ * ‖h‖ := by
    intro h hh1
    have hae : ∀ᵐ x ∂(volume : Measure ℝ),
        ‖(nemytskiiH1 F hF hF0 (u + h) - nemytskiiH1 F hF hF0 u -
            nemytskiiH1DerivCLM F hF u h : Lp ℝ 2 (volume : Measure ℝ)) x‖ ≤
          ‖((C * ‖h‖) • h1ValueL h : Lp ℝ 2 (volume : Measure ℝ)) x‖ := by
      filter_upwards [
        Lp.coeFn_sub (nemytskiiH1 F hF hF0 (u + h) - nemytskiiH1 F hF hF0 u)
          (nemytskiiH1DerivCLM F hF u h),
        Lp.coeFn_sub (nemytskiiH1 F hF hF0 (u + h)) (nemytskiiH1 F hF hF0 u),
        nemytskiiH1_ae F hF hF0 (u + h), nemytskiiH1_ae F hF hF0 u,
        nemytskiiH1DerivCLM_ae F hF u h,
        Lp.coeFn_smul (C * ‖h‖) (h1ValueL h), h1ContCLM_ae_eq h] with x hsub1 hsub2 h1 h2 h3 hs hc
      rw [hsub1, Pi.sub_apply, hsub2, Pi.sub_apply, h1, h2, h3, hs, Pi.smul_apply, smul_eq_mul,
        ← hc, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (mul_nonneg hC0 (norm_nonneg h))]
      have ha_mem : h1ContCLM u x ∈ Icc (-(‖u‖ + 1)) (‖u‖ + 1) :=
        abs_le.mp ((abs_h1ContCLM_le_norm u x).trans (by linarith))
      have hab_mem : h1ContCLM u x + h1ContCLM h x ∈ Icc (-(‖u‖ + 1)) (‖u‖ + 1) := by
        rw [← add_apply, ← map_add]
        exact h1ContCLM_add_mem_Icc (by simpa only [add_sub_cancel_left] using hh1) x
      rw [show h1ContCLM (u + h) x = h1ContCLM u x + h1ContCLM h x from
        (by rw [map_add, add_apply])]
      exact (abs_taylor_rem_le_of_contDiff_two hF hC0 hC ha_mem hab_mem).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (abs_h1ContCLM_le_norm h x) hC0) (abs_nonneg _))
    calc ‖nemytskiiH1 F hF hF0 (u + h) - nemytskiiH1 F hF hF0 u - nemytskiiH1DerivCLM F hF u h‖
        ≤ ‖(C * ‖h‖) • h1ValueL h‖ := Lp.norm_le_norm_of_ae_le hae
      _ = (C * ‖h‖) * ‖h1ValueL h‖ := by
          rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hC0 (norm_nonneg h))]
      _ ≤ (C * ‖h‖) * ‖h‖ :=
          mul_le_mul_of_nonneg_left (norm_h1ValueL_le h) (mul_nonneg hC0 (norm_nonneg h))
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  refine Metric.eventually_nhds_iff.mpr
    ⟨min 1 (ε / (C + 1)), lt_min zero_lt_one (div_pos hε (by positivity)), fun {h} hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  have hC_le : C * ‖h‖ ≤ ε := by
    have h1 := hh.le.trans (min_le_right _ _)
    calc C * ‖h‖ ≤ (C + 1) * ‖h‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h)
      _ ≤ (C + 1) * (ε / (C + 1)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  exact (hbound h (hh.le.trans (min_le_left _ _))).trans
    (mul_le_mul_of_nonneg_right hC_le (norm_nonneg h))

/-- Exact Fréchet derivative of `nemytskiiH1 F hF hF0` at `u : H¹(ℝ)`. -/
theorem fderiv_nemytskiiH1_eq (u : W1p (volume : Measure ℝ) ⊤ 2) :
    fderiv ℝ (nemytskiiH1 F hF hF0) u = nemytskiiH1DerivCLM F hF u :=
  (hasFDerivAt_nemytskiiH1 F hF hF0 u).fderiv

/-- **`C¹` regularity of `nemytskiiH1`**: `nemytskiiH1 F hF hF0` is `ContDiff ℝ 1`. -/
theorem contDiff_one_nemytskiiH1 : ContDiff ℝ 1 (nemytskiiH1 F hF hF0) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun u ↦ (hasFDerivAt_nemytskiiH1 F hF hF0 u).differentiableAt, ?_⟩
  rw [show fderiv ℝ (nemytskiiH1 F hF hF0) = nemytskiiH1DerivCLM F hF from
    funext (fderiv_nemytskiiH1_eq F hF hF0)]
  exact continuous_nemytskiiH1DerivCLM F hF

/-- **Strict Fréchet differentiability of `nemytskiiH1`** at every `u ∈ H¹(ℝ)`. -/
theorem hasStrictFDerivAt_nemytskiiH1 (u : W1p (volume : Measure ℝ) ⊤ 2) :
    HasStrictFDerivAt (nemytskiiH1 F hF hF0) (nemytskiiH1DerivCLM F hF u) u := by
  have hcd := (contDiff_one_nemytskiiH1 F hF hF0).contDiffAt.hasStrictFDerivAt_fderiv (x := u)
    (by norm_num)
  rwa [fderiv_nemytskiiH1_eq F hF hF0 u] at hcd

/-- **Nemytskii composition operator on `H²(ℝ)`**: `u ↦ F ∘ u : H²(ℝ) → L²(ℝ)` (`F ∈ C²(ℝ)`). -/
def nemytskiiH2 (u : Wkp (volume : Measure ℝ) ⊤ 2 2) : Lp ℝ 2 (volume : Measure ℝ) :=
  nemytskiiH1 F hF hF0 (h2ToH1L u)

/-- Definitional expansion of `nemytskiiH2`. -/
theorem nemytskiiH2_def (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    nemytskiiH2 F hF hF0 u = nemytskiiH1 F hF hF0 (h2ToH1L u) := (rfl)

/-- Almost-everywhere formula for `nemytskiiH2 F hF hF0 u` in terms of `h2ContCLM u`. -/
theorem nemytskiiH2_ae (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    (nemytskiiH2 F hF hF0 u : ℝ → ℝ) =ᵐ[volume] fun x ↦ F (h2ContCLM u x) :=
  nemytskiiH1_ae F hF hF0 (h2ToH1L u)

/-- Almost-everywhere formula for `nemytskiiH2 F hF hF0 u` in terms of `h2ValueL u`. -/
theorem nemytskiiH2_value_ae (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    (nemytskiiH2 F hF hF0 u : ℝ → ℝ) =ᵐ[volume] fun x ↦ F (h2ValueL u x) := by
  rw [nemytskiiH2_def, h2ValueL_apply]; exact nemytskiiH1_value_ae F hF hF0 (h2ToH1L u)

@[simp, grind =] theorem nemytskiiH2_zero : nemytskiiH2 F hF hF0 0 = 0 := by
  simp [nemytskiiH2_def]

/-- Fréchet differentiability of `nemytskiiH2`. -/
theorem hasFDerivAt_nemytskiiH2 (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    HasFDerivAt (nemytskiiH2 F hF hF0) (nemytskiiH2DerivCLM F hF u) u :=
  (hasFDerivAt_nemytskiiH1 F hF hF0 (h2ToH1L u)).comp u h2ToH1L.hasFDerivAt

/-- Exact Fréchet derivative of `nemytskiiH2 F hF hF0` at `u : H²(ℝ)`. -/
theorem fderiv_nemytskiiH2_eq (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    fderiv ℝ (nemytskiiH2 F hF hF0) u = nemytskiiH2DerivCLM F hF u :=
  (hasFDerivAt_nemytskiiH2 F hF hF0 u).fderiv

/-- **`C¹` regularity of `nemytskiiH2`**: `nemytskiiH2 F hF hF0 : H²(ℝ) → L²(ℝ)` is `C¹`. -/
theorem contDiff_one_nemytskiiH2 : ContDiff ℝ 1 (nemytskiiH2 F hF hF0) :=
  (contDiff_one_nemytskiiH1 F hF hF0).comp h2ToH1L.contDiff

/-- **Strict Fréchet differentiability of `nemytskiiH2`** at every `u ∈ H²(ℝ)`. -/
theorem hasStrictFDerivAt_nemytskiiH2 (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    HasStrictFDerivAt (nemytskiiH2 F hF hF0) (nemytskiiH2DerivCLM F hF u) u :=
  (hasStrictFDerivAt_nemytskiiH1 F hF hF0 (h2ToH1L u)).comp u h2ToH1L.hasStrictFDerivAt

/-- The linearization of `u ↦ u'' - F(u)` at `u ∈ H²(ℝ)` equals `schrodingerOpCLM` with
potential `x ↦ F'(u(x))`. -/
theorem h2SecondDerivL_sub_fderiv_nemytskiiH2_eq_schrodingerOpCLM
    (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    h2SecondDerivL - fderiv ℝ (nemytskiiH2 F hF hF0) u =
      schrodingerOpCLM (nemytskiiDerivBCF F hF (h2ToH1L u)) := by
  rw [fderiv_nemytskiiH2_eq]; refine ContinuousLinearMap.ext fun v ↦ ?_
  change h2SecondDerivL v - nemytskiiH2DerivCLM F hF u v = _
  rw [nemytskiiH2DerivCLM_apply, schrodingerOpCLM_apply]

end Nemytskii

/-! ### Section 6: Nontrivial positive and sharpness witnesses -/

/-- Bounded continuous strictly positive Gaussian-bump potential `x ↦ 1 + exp (-x²)` on `ℝ`. -/
def gaussianShiftBCF : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x : ℝ ↦ 1 + Real.exp (-x ^ 2))
    (continuous_const.add (Real.continuous_exp.comp (continuous_neg.comp (continuous_pow 2))))
    2 fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      linarith [Real.exp_le_one_iff.mpr (show -x ^ 2 ≤ 0 by nlinarith [sq_nonneg x])]

@[simp, grind =] theorem gaussianShiftBCF_apply (x : ℝ) :
    gaussianShiftBCF x = 1 + Real.exp (-x ^ 2) := (rfl)

/-- `gaussianShiftBCF x → 1` as `x → +∞`. -/
theorem tendsto_gaussianShiftBCF_atTop : Tendsto (gaussianShiftBCF : ℝ → ℝ) atTop (𝓝 1) := by
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-x ^ 2)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
  rw [show (gaussianShiftBCF : ℝ → ℝ) = fun x ↦ 1 + Real.exp (-x ^ 2) from
    funext gaussianShiftBCF_apply]
  simpa only [add_zero] using tendsto_const_nhds.add hexp

/-- `gaussianShiftBCF x → 1` as `x → -∞`. -/
theorem tendsto_gaussianShiftBCF_atBot : Tendsto (gaussianShiftBCF : ℝ → ℝ) atBot (𝓝 1) := by
  have hsq : Tendsto (fun x : ℝ ↦ x ^ 2) atBot atTop := by
    have h := (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      (tendsto_neg_atBot_atTop : Tendsto (fun x : ℝ ↦ -x) atBot atTop)
    simpa only [Function.comp_def, neg_sq] using h
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-x ^ 2)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsq)
  rw [show (gaussianShiftBCF : ℝ → ℝ) = fun x ↦ 1 + Real.exp (-x ^ 2) from
    funext gaussianShiftBCF_apply]
  simpa only [add_zero] using tendsto_const_nhds.add hexp

/-- Strict positivity `0 < gaussianShiftBCF s` everywhere on `ℝ`. -/
theorem gaussianShiftBCF_pos (s : ℝ) : 0 < gaussianShiftBCF s := by
  rw [gaussianShiftBCF_apply]; positivity

/-- **Nontrivial positive witness**: `u ↦ u'' - (1 + exp (-x²)) u : H²(ℝ) ≃L[ℝ] L²(ℝ)` is a
continuous linear equivalence. -/
@[expose] def gaussianSchrodingerCLE :
    Wkp (volume : Measure ℝ) ⊤ 2 2 ≃L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  schrodingerOpCLE gaussianShiftBCF zero_lt_one tendsto_gaussianShiftBCF_atTop
    tendsto_gaussianShiftBCF_atBot gaussianShiftBCF_pos

/-- Active nontriviality of `schrodingerOpCLM gaussianShiftBCF` on `realLineGaussianH2`. -/
theorem schrodingerOpCLM_gaussianShiftBCF_ne_zero :
    schrodingerOpCLM gaussianShiftBCF realLineGaussianH2 ≠ 0 := fun h ↦
  realLineGaussianH2_ne_zero <| injective_schrodingerOpCLM_of_pos gaussianShiftBCF_pos
    (by rw [h, map_zero])

/-- **Sharpness witness at `c = 0`**: `linEllipticConstCLM 0 : H²(ℝ) →L[ℝ] L²(ℝ)` fails to be
surjective (any smooth nonnegative nonzero compactly supported bump `φ` has `∫ φ > 0`, whereas
every `u''` for `u ∈ H²(ℝ)` satisfies `∫ u'' = u'(+∞) - u'(-∞) = 0`). -/
theorem not_surjective_linEllipticConstCLM_zero :
    ¬ Function.Surjective (linEllipticConstCLM 0) := by
  let φ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hφ_mem : MemLp (φ : ℝ → ℝ) 2 (volume : Measure ℝ) :=
    φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
  let f : Lp ℝ 2 (volume : Measure ℝ) := hφ_mem.toLp (φ : ℝ → ℝ)
  intro hsurj; obtain ⟨u, hu⟩ := hsurj f
  have hu2 : (h2SecondDerivL u : ℝ → ℝ) =ᵐ[volume] (φ : ℝ → ℝ) := by
    have hsub : linEllipticConstCLM 0 u = h2SecondDerivL u := by
      rw [linEllipticConstCLM_apply, zero_smul, sub_zero]
    rw [hsub] at hu
    exact (by rw [hu] : (h2SecondDerivL u : ℝ → ℝ) = (f : ℝ → ℝ)) ▸ hφ_mem.coeFn_toLp
  have hint0 : ∫ x : ℝ, (φ : ℝ → ℝ) x = 0 := by
    simpa only [sub_zero] using integral_of_hasDerivAt_of_tendsto
      (hasDerivAt_h2DerivContCLM_of_ae_eq u φ.continuous hu2)
      (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport)
      (tendsto_h2DerivContCLM_atBot u) (tendsto_h2DerivContCLM_atTop u)
  have hpos : 0 < ∫ x : ℝ, (φ : ℝ → ℝ) x :=
    φ.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 0) φ.hasCompactSupport
      (fun _ ↦ φ.nonneg) (by
        have h0 : φ 0 = 1 := φ.one_of_mem_closedBall (by simp [φ.rIn_pos.le])
        linarith)
  linarith

end RealLineElliptic
