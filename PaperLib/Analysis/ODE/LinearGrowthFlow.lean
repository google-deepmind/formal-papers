/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Dynamics.Flow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.ODE.Gronwall.Integrable
import TauCeti.Dynamics.Flow.OfLipschitz

/-!
# Global Flows of Smooth Linear-Growth Vector Fields

This module constructs the true, un-cutoff global continuous flow `ODE.flowOfLinearGrowth`
(`Flow ℝ E`) for any smooth (`ContDiff ℝ ∞ v`) autonomous vector field `v : E → E` on a
finite-dimensional real inner product space `E` satisfying a global linear-growth bound
`‖v x‖ ≤ A * ‖x‖ + B` (`0 ≤ A`, `0 ≤ B`), under standard Lean axioms.

## Construction Overview

1. **Radial bump cutoffs**: For each `R > 0`, a smooth radial bump function
   `χ_R : ContDiffBump (0 : E)` with `rIn = R` and `rOut = R + 1` defines a compactly supported
   `C^∞` vector field `v_R x := χ_R x • v x`. By `ContDiff.lipschitzWith_of_hasCompactSupport`,
   `v_R` is globally Lipschitz and generates a global Lipschitz flow
   `Φ_R := TauCeti.flowOfLipschitz v_R hLip` that satisfies the same linear-growth bound
   `‖v_R x‖ ≤ A * ‖x‖ + B`.
2. **Two-sided a priori Grönwall bound**: Any differentiable trajectory `γ : ℝ → E` of any field
   `w : E → E` with `‖w x‖ ≤ A * ‖x‖ + B` satisfies `‖γ s‖ ≤ (‖γ 0‖ + B * |s|) * Real.exp (A * |s|)`
   for both positive and negative times `s : ℝ` (via `TauCeti.le_mul_exp_of_le_add_mul_integral`
   forward and time reversal `s ↦ γ (-s)` backward).
3. **Cutoff-radius stabilization**: Setting
   `ODE.linearGrowthRadius A B t x := (‖x‖ + B * |t|) * Real.exp (A * |t|) + 1`, every orbit
   segment `{Φ_R s x | s ∈ Set.uIcc 0 t}` with `R ≥ linearGrowthRadius A B t x` stays strictly
   inside the closed ball of radius `R` where `v_R = v`. By
   `TauCeti.flowOfLipschitz_apply_eq_of_eqOn`, `Φ_R t x` is independent of `R` once
   `R ≥ linearGrowthRadius A B t x`.
4. **Global flow and uniqueness**: Assembling `t, x ↦ Φ_{linearGrowthRadius A B t x} t x` yields a
   jointly continuous `Flow ℝ E` whose orbits solve `γ' = v ∘ γ` globally, agree with every local
   or global integral curve of `v` starting at the same point, and satisfy the sharp Grönwall
   norm bound.

## Main declarations

- `ODE.linearGrowthRadius`, `ODE.linearGrowthRadius_def`, `ODE.linearGrowthRadius_zero`.
- `ODE.flowOfLinearGrowth`: global continuous flow of a smooth linear-growth vector field.
- `ODE.hasDerivAt_flowOfLinearGrowth`, `ODE.isIntegralCurve_flowOfLinearGrowth`: orbits are
  differentiable integral curves of `v`.
- `ODE.norm_flowOfLinearGrowth_le`: sharp two-sided Grönwall norm bound along flow orbits.
- `ODE.eq_flowOfLinearGrowth_of_hasDerivAt`, `ODE.eq_flowOfLinearGrowth_of_isIntegralCurveOn`:
  global and interval uniqueness of integral curves.
- `ODE.forall_flowOfLinearGrowth_eq_self_iff`: equilibrium characterization `v x = 0`.
- `ODE.flowOfLinearGrowth_congr`, `ODE.flowOfLinearGrowth_eq_add_integral`.
- `ODE.flowOfLinearGrowth_neg_id_witness`, `ODE.flowOfLinearGrowth_nonLipschitz_witness`: concrete
  non-degenerate witnesses, including a smooth linear-growth non-Lipschitz planar field.

## References

* Andrew Flynn, Vassilios A. Tsachouridis, Andreas Amann, *Seeing double with a multifunctional
  reservoir computer*, arXiv:2305.05799 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff NNReal

namespace ODE

section LinearGrowthRadius

/-- **A priori cutoff radius** for a vector field with linear-growth constants `A, B ≥ 0`: any
trajectory starting at `x` stays strictly inside `Metric.closedBall 0 (linearGrowthRadius A B t x)`
throughout `Set.uIcc 0 t`. -/
@[expose] noncomputable def linearGrowthRadius {E : Type*} [NormedAddCommGroup E]
    (A B : ℝ) (t : ℝ) (x : E) : ℝ :=
  (‖x‖ + B * |t|) * Real.exp (A * |t|) + 1

/-- Unapplied definitional equation for `ODE.linearGrowthRadius`. -/
theorem linearGrowthRadius_def {E : Type*} [NormedAddCommGroup E] :
    @linearGrowthRadius E _ = fun A B t x ↦ (‖x‖ + B * |t|) * Real.exp (A * |t|) + 1 :=
  rfl

/-- At `t = 0`, the a priori cutoff radius reduces to `‖x‖ + 1`. -/
@[simp]
theorem linearGrowthRadius_zero {E : Type*} [NormedAddCommGroup E] (A B : ℝ) (x : E) :
    linearGrowthRadius A B 0 x = ‖x‖ + 1 := by
  simp [linearGrowthRadius]

private lemma linearGrowthRadius_pos {E : Type*} [NormedAddCommGroup E]
    {A B : ℝ} (hB : 0 ≤ B) (t : ℝ) (x : E) :
    0 < linearGrowthRadius A B t x := by
  unfold linearGrowthRadius
  have h1 : 0 ≤ ‖x‖ + B * |t| := add_nonneg (norm_nonneg x) (mul_nonneg hB (abs_nonneg t))
  have h2 : 0 ≤ (‖x‖ + B * |t|) * Real.exp (A * |t|) := mul_nonneg h1 (Real.exp_pos _).le
  linarith

private lemma linearGrowthRadius_le_of_le {E : Type*} [NormedAddCommGroup E]
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) {t T : ℝ} (ht : |t| ≤ T)
    {x : E} {M : ℝ} (hx : ‖x‖ ≤ M) :
    linearGrowthRadius A B t x ≤ (M + B * T) * Real.exp (A * T) + 1 := by
  unfold linearGrowthRadius
  have hbase : ‖x‖ + B * |t| ≤ M + B * T :=
    add_le_add hx (mul_le_mul_of_nonneg_left ht hB)
  have hexp : Real.exp (A * |t|) ≤ Real.exp (A * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hA)
  have hnonneg : 0 ≤ ‖x‖ + B * |t| :=
    add_nonneg (norm_nonneg _) (mul_nonneg hB (abs_nonneg _))
  linarith [mul_le_mul hbase hexp (Real.exp_pos _).le (hnonneg.trans hbase)]

private lemma linearGrowthRadius_mono {E : Type*} [NormedAddCommGroup E]
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) {t₁ t₂ : ℝ} (ht : |t₁| ≤ |t₂|)
    {x₁ x₂ : E} (hx : ‖x₁‖ ≤ ‖x₂‖) :
    linearGrowthRadius A B t₁ x₁ ≤ linearGrowthRadius A B t₂ x₂ :=
  linearGrowthRadius_le_of_le hA hB ht hx

private lemma abs_le_of_mem_uIcc {τ t : ℝ} (hτ : τ ∈ uIcc 0 t) : |τ| ≤ |t| := by
  rcases le_total 0 t with ht | ht
  · rw [uIcc_of_le ht] at hτ
    rw [abs_of_nonneg hτ.1, abs_of_nonneg ht]
    exact hτ.2
  · rw [uIcc_of_ge ht] at hτ
    rw [abs_of_nonpos hτ.2, abs_of_nonpos ht]
    exact neg_le_neg hτ.1

end LinearGrowthRadius

section GronwallHelpers

private lemma norm_le_of_hasDerivWithinAt_nonneg {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : E → E} {γ : ℝ → E} {b A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hderiv : ∀ s ∈ Icc 0 b, HasDerivWithinAt γ (w (γ s)) (Icc 0 b) s)
    (hbound : ∀ x : E, ‖w x‖ ≤ A * ‖x‖ + B) :
    ∀ t ∈ Icc 0 b, ‖γ t‖ ≤ (‖γ 0‖ + B * t) * Real.exp (A * t) := by
  intro t ht
  have ht0 : 0 ≤ t := ht.1
  let φ : ℝ → ℝ := fun s ↦ ‖γ s‖
  have hz : ContinuousOn γ (Icc 0 t) := fun s hs ↦
    (hderiv s ⟨hs.1, hs.2.trans ht.2⟩).continuousWithinAt.mono (Icc_subset_Icc_right ht.2)
  have hφ : ContinuousOn φ (Icc 0 t) := hz.norm
  let ψ : ℝ → ℝ := fun s ↦ A * φ s + B
  have hψ : ContinuousOn ψ (Icc 0 t) := (continuousOn_const.mul hφ).add continuousOn_const
  have hψ_int : IntegrableOn ψ (Icc 0 t) := hψ.integrableOn_Icc
  let F : ℝ → ℝ := fun r ↦ ‖γ 0‖ + ∫ s in (0 : ℝ)..r, ψ s
  have hF_cont : ContinuousOn F (Icc 0 t) := by
    have hprim : ContinuousOn (fun r ↦ ∫ s in (0 : ℝ)..r, ψ s) (Icc 0 t) := by
      have h0 := intervalIntegral.continuousOn_primitive_interval (μ := volume)
        (by rwa [uIcc_of_le ht0] : IntegrableOn ψ (uIcc 0 t))
      rwa [uIcc_of_le ht0] at h0
    exact continuousOn_const.add hprim
  have hF_deriv : ∀ r ∈ Ico 0 t, HasDerivWithinAt F (ψ r) (Ici r) r := by
    intro r hr
    have hmem : Icc 0 t ∈ 𝓝[>] r := Icc_mem_nhdsGT_of_mem hr
    have hsub : uIcc 0 r ⊆ Icc 0 t := by
      rw [uIcc_of_le hr.1]
      exact Icc_subset_Icc_right hr.2.le
    have hint_prim : HasDerivWithinAt (fun u ↦ ∫ s in (0 : ℝ)..u, ψ s) (ψ r) (Ici r) r :=
      intervalIntegral.integral_hasDerivWithinAt_right (hψ_int.mono_set hsub).intervalIntegrable
        ((hψ.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc r).filter_mono
          (nhdsWithin_le_of_mem hmem))
        ((hψ r (Ico_subset_Icc_self hr)).mono_of_mem_nhdsWithin hmem)
    exact hint_prim.const_add ‖γ 0‖
  have hint_le : ∀ r ∈ Icc 0 t, φ r ≤ (‖γ 0‖ + B * t) + A * ∫ s in (0 : ℝ)..r, φ s := by
    intro r hr
    have hderiv_r : ∀ u ∈ Ico 0 t, HasDerivWithinAt γ (w (γ u)) (Ici u) u := fun u hu ↦
      (hderiv u ⟨hu.1, hu.2.le.trans ht.2⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨hu.1, lt_of_lt_of_le hu.2 ht.2⟩)
    have hbound_r : ∀ u ∈ Ico 0 t, ‖w (γ u)‖ ≤ ψ u := fun u _ ↦ hbound (γ u)
    have hnorm_le : ‖γ r‖ ≤ F r :=
      image_norm_le_of_norm_deriv_right_le_deriv_boundary' hz hderiv_r
        (by simp [F]) hF_cont hF_deriv hbound_r hr
    have hsub_Icc : Icc 0 r ⊆ Icc 0 t := Icc_subset_Icc_right hr.2
    have hφ_at : IntervalIntegrable φ volume 0 r := by
      have hi : IntegrableOn φ (uIcc 0 r) := by
        rw [uIcc_of_le hr.1]
        exact (hφ.mono hsub_Icc).integrableOn_Icc
      exact hi.intervalIntegrable
    have hB_at : IntervalIntegrable (fun _ : ℝ ↦ B) volume 0 r := intervalIntegrable_const
    have hF_eq : F r = ‖γ 0‖ + B * r + A * ∫ s in (0 : ℝ)..r, φ s := by
      simp only [F, ψ]
      rw [intervalIntegral.integral_add (hφ_at.const_mul A) hB_at,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
        smul_eq_mul, sub_zero]
      ring
    rw [hF_eq] at hnorm_le
    have hB_rt : B * r ≤ B * t := mul_le_mul_of_nonneg_left hr.2 hB
    linarith
  have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral hφ.integrableOn_Icc hA
    ((ae_restrict_mem measurableSet_Icc).mono fun r hr ↦ hint_le r hr)
    ⟨ht0, le_rfl⟩ (hint_le t ⟨ht0, le_rfl⟩)
  simpa [φ] using hgron

private lemma norm_le_of_isIntegralCurveOn_uIcc {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : E → E} {γ : ℝ → E} {t A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hγ : IsIntegralCurveOn γ (fun _ y ↦ w y) (uIcc 0 t))
    (hbound : ∀ x : E, ‖w x‖ ≤ A * ‖x‖ + B) :
    ∀ s ∈ uIcc 0 t, ‖γ s‖ ≤ (‖γ 0‖ + B * |s|) * Real.exp (A * |s|) := by
  rcases le_total 0 t with ht | ht
  · rw [uIcc_of_le ht] at hγ ⊢
    intro s hs
    have h1 := norm_le_of_hasDerivWithinAt_nonneg hA hB
      (fun u hu ↦ hγ u hu) hbound s hs
    rwa [abs_of_nonneg hs.1]
  · rw [uIcc_of_ge ht] at hγ ⊢
    intro s hs
    let γ' : ℝ → E := fun u ↦ γ (-u)
    let w' : E → E := fun x ↦ -w x
    have hbound' : ∀ x : E, ‖w' x‖ ≤ A * ‖x‖ + B := fun x ↦ by
      simpa [w'] using hbound x
    have hderiv' : ∀ u ∈ Icc 0 (-t), HasDerivWithinAt γ' (w' (γ' u)) (Icc 0 (-t)) u := by
      intro u hu
      have hneg_mem : -u ∈ Icc t 0 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have hmaps : MapsTo (fun r : ℝ ↦ -r) (Icc 0 (-t)) (Icc t 0) := fun r hr ↦
        ⟨by linarith [hr.2], by linarith [hr.1]⟩
      have hcomp := (hγ (-u) hneg_mem).scomp u (hasDerivAt_neg u).hasDerivWithinAt hmaps
      convert hcomp using 1
      · rfl
      · simp [w', γ']
    have hs' : -s ∈ Icc 0 (-t) := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have h1 := norm_le_of_hasDerivWithinAt_nonneg hA hB hderiv' hbound' (-s) hs'
    have habs : |s| = -s := abs_of_nonpos hs.2
    simpa [γ', habs] using h1

end GronwallHelpers

section CutoffFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private def radialBump (R : ℝ) (hR : 0 < R) : ContDiffBump (0 : E) where
  rIn := R
  rOut := R + 1
  rIn_pos := hR
  rIn_lt_rOut := lt_add_one R

private noncomputable def cutoffField (v : E → E) (R : ℝ) (hR : 0 < R) (x : E) : E :=
  (radialBump R hR).toFun x • v x

omit [FiniteDimensional ℝ E] in
private lemma cutoffField_contDiff (v : E → E) (hv : ContDiff ℝ ∞ v) (R : ℝ) (hR : 0 < R) :
    ContDiff ℝ ∞ (cutoffField v R hR) := by
  have hb : ContDiff ℝ ∞ (fun x : E ↦ (radialBump R hR).toFun x) :=
    (radialBump R hR).contDiff
  exact hb.smul hv

private lemma cutoffField_hasCompactSupport (v : E → E) (R : ℝ) (hR : 0 < R) :
    HasCompactSupport (cutoffField v R hR) := by
  have hb : HasCompactSupport (fun x : E ↦ (radialBump R hR).toFun x) :=
    (radialBump R hR).hasCompactSupport
  exact hb.smul_right

private lemma cutoffField_exists_lipschitzWith (v : E → E) (hv : ContDiff ℝ ∞ v)
    (R : ℝ) (hR : 0 < R) :
    ∃ K : ℝ≥0, LipschitzWith K (cutoffField v R hR) :=
  (cutoffField_contDiff v hv R hR).lipschitzWith_of_hasCompactSupport
    (cutoffField_hasCompactSupport v R hR) (by simp)

private noncomputable def cutoffLipConst (v : E → E) (hv : ContDiff ℝ ∞ v)
    (R : ℝ) (hR : 0 < R) : ℝ≥0 :=
  Classical.choose (cutoffField_exists_lipschitzWith v hv R hR)

private lemma cutoffField_lipschitzWith (v : E → E) (hv : ContDiff ℝ ∞ v)
    (R : ℝ) (hR : 0 < R) :
    LipschitzWith (cutoffLipConst v hv R hR) (cutoffField v R hR) :=
  Classical.choose_spec (cutoffField_exists_lipschitzWith v hv R hR)

private noncomputable def cutoffFlow (v : E → E) (hv : ContDiff ℝ ∞ v)
    (R : ℝ) (hR : 0 < R) : Flow ℝ E :=
  TauCeti.flowOfLipschitz (cutoffField v R hR) (cutoffField_lipschitzWith v hv R hR)

omit [FiniteDimensional ℝ E] in
private lemma cutoffField_eq_of_norm_le (v : E → E) {R : ℝ} (hR : 0 < R)
    {x : E} (hx : ‖x‖ ≤ R) :
    cutoffField v R hR x = v x := by
  have hmem : x ∈ Metric.closedBall (0 : E) (radialBump (E := E) R hR).rIn := by
    simpa [radialBump, Metric.mem_closedBall, dist_zero_right] using hx
  have h1 : (radialBump (E := E) R hR).toFun x = 1 :=
    (radialBump (E := E) R hR).one_of_mem_closedBall hmem
  simp [cutoffField, h1]

omit [FiniteDimensional ℝ E] in
private lemma cutoffField_norm_le {v : E → E} {A B : ℝ}
    (hlin : ∀ x : E, ‖v x‖ ≤ A * ‖x‖ + B) (R : ℝ) (hR : 0 < R) (x : E) :
    ‖cutoffField v R hR x‖ ≤ A * ‖x‖ + B := by
  have hnn : 0 ≤ (radialBump (E := E) R hR).toFun x :=
    ContDiffBump.nonneg (radialBump (E := E) R hR)
  have hle : (radialBump (E := E) R hR).toFun x ≤ 1 := (radialBump (E := E) R hR).le_one
  calc
    ‖cutoffField v R hR x‖ = (radialBump R hR).toFun x * ‖v x‖ := by
      rw [cutoffField, norm_smul, Real.norm_of_nonneg hnn]
    _ ≤ 1 * ‖v x‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg (v x))
    _ = ‖v x‖ := one_mul _
    _ ≤ A * ‖x‖ + B := hlin x

private lemma cutoffFlow_norm_le {v : E → E} (hv : ContDiff ℝ ∞ v) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hlin : ∀ x : E, ‖v x‖ ≤ A * ‖x‖ + B)
    {R : ℝ} (hR : 0 < R) (x : E) (t : ℝ) :
    ‖cutoffFlow v hv R hR t x‖ ≤ (‖x‖ + B * |t|) * Real.exp (A * |t|) := by
  have hcurve : IsIntegralCurveOn (fun s ↦ cutoffFlow v hv R hR s x)
      (fun _ y ↦ cutoffField v R hR y) (uIcc 0 t) :=
    (TauCeti.isIntegralCurve_flowOfLipschitz
      (cutoffField_lipschitzWith v hv R hR) x).isIntegralCurveOn (uIcc 0 t)
  have hbound := norm_le_of_isIntegralCurveOn_uIcc hA hB hcurve
    (cutoffField_norm_le hlin R hR) t right_mem_uIcc
  simpa using hbound

private lemma cutoffField_eq_along_orbit {v : E → E} (hv : ContDiff ℝ ∞ v) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hlin : ∀ x : E, ‖v x‖ ≤ A * ‖x‖ + B)
    {R : ℝ} (hR : 0 < R) {t : ℝ} {x : E} (hRad : linearGrowthRadius A B t x ≤ R) :
    ∀ τ ∈ uIcc 0 t,
      cutoffField v R hR (cutoffFlow v hv R hR τ x) = v (cutoffFlow v hv R hR τ x) := by
  intro τ hτ
  apply cutoffField_eq_of_norm_le v hR
  have hτ_abs := abs_le_of_mem_uIcc hτ
  have h1 := cutoffFlow_norm_le hv hA hB hlin hR x τ
  have h2 : (‖x‖ + B * |τ|) * Real.exp (A * |τ|) + 1 ≤ linearGrowthRadius A B t x :=
    linearGrowthRadius_mono hA hB hτ_abs le_rfl
  linarith

private lemma cutoffFlow_apply_eq_of_ge {v : E → E} (hv : ContDiff ℝ ∞ v) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hlin : ∀ x : E, ‖v x‖ ≤ A * ‖x‖ + B)
    {t : ℝ} {x : E} {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (h1 : linearGrowthRadius A B t x ≤ R₁) (h2 : linearGrowthRadius A B t x ≤ R₂) :
    cutoffFlow v hv R₁ hR₁ t x = cutoffFlow v hv R₂ hR₂ t x := by
  apply TauCeti.flowOfLipschitz_apply_eq_of_eqOn
  intro τ hτ
  have hτ_abs := abs_le_of_mem_uIcc hτ
  have hnorm1 := cutoffFlow_norm_le hv hA hB hlin hR₂ x τ
  have hnorm2 : (‖x‖ + B * |τ|) * Real.exp (A * |τ|) + 1 ≤ linearGrowthRadius A B t x :=
    linearGrowthRadius_mono hA hB hτ_abs le_rfl
  have heq₁ : cutoffField v R₁ hR₁ (cutoffFlow v hv R₂ hR₂ τ x) =
      v (cutoffFlow v hv R₂ hR₂ τ x) :=
    cutoffField_eq_of_norm_le v hR₁ (by linarith)
  have heq₂ : cutoffField v R₂ hR₂ (cutoffFlow v hv R₂ hR₂ τ x) =
      v (cutoffFlow v hv R₂ hR₂ τ x) :=
    cutoffField_eq_of_norm_le v hR₂ (by linarith)
  change cutoffField v R₁ hR₁ (cutoffFlow v hv R₂ hR₂ τ x) =
    cutoffField v R₂ hR₂ (cutoffFlow v hv R₂ hR₂ τ x)
  rw [heq₁, heq₂]

end CutoffFlow

section GlobalFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Global continuous flow of a smooth linear-growth vector field**: for any `C^∞` vector field
`v : E → E` on a finite-dimensional real inner product space satisfying `‖v x‖ ≤ A * ‖x‖ + B`
(`0 ≤ A`, `0 ≤ B`), `ODE.flowOfLinearGrowth` is the unique global `Flow ℝ E` generated by `v`. -/
noncomputable def flowOfLinearGrowth
    (v : E → E) (hv : ContDiff ℝ ∞ v) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hlin : ∀ x : E, ‖v x‖ ≤ A * ‖x‖ + B) : Flow ℝ E where
  toFun t x :=
    cutoffFlow v hv (linearGrowthRadius A B t x) (linearGrowthRadius_pos hB t x) t x
  cont' := by
    rw [continuous_iff_continuousAt]
    intro p₀
    let T : ℝ := |p₀.1| + 1
    let M : ℝ := ‖p₀.2‖ + 1
    let R : ℝ := (M + B * T) * Real.exp (A * T) + 1
    have hR : 0 < R := by
      have h1 : 0 ≤ M + B * T := add_nonneg (by positivity) (mul_nonneg hB (by positivity))
      have h2 : 0 ≤ (M + B * T) * Real.exp (A * T) := mul_nonneg h1 (Real.exp_pos _).le
      linarith
    let U : Set (ℝ × E) := {p | |p.1| < T ∧ ‖p.2‖ < M}
    have hU_open : IsOpen U :=
      ((continuous_abs.comp continuous_fst).isOpen_preimage _ isOpen_Iio).inter
        ((continuous_norm.comp continuous_snd).isOpen_preimage _ isOpen_Iio)
    have hp₀ : p₀ ∈ U := ⟨lt_add_one _, lt_add_one _⟩
    have heq : Function.uncurry (fun t x ↦
        cutoffFlow v hv (linearGrowthRadius A B t x) (linearGrowthRadius_pos hB t x) t x)
        =ᶠ[𝓝 p₀] Function.uncurry (cutoffFlow v hv R hR).toFun := by
      filter_upwards [hU_open.mem_nhds hp₀] with p hp
      change cutoffFlow v hv (linearGrowthRadius A B p.1 p.2)
        (linearGrowthRadius_pos hB p.1 p.2) p.1 p.2 = cutoffFlow v hv R hR p.1 p.2
      apply cutoffFlow_apply_eq_of_ge hv hA hB hlin _ hR le_rfl
      exact linearGrowthRadius_le_of_le hA hB hp.1.le hp.2.le
    exact (cutoffFlow v hv R hR).cont'.continuousAt.congr_of_eventuallyEq heq
  map_add' t s x := by
    let y := cutoffFlow v hv (linearGrowthRadius A B s x) (linearGrowthRadius_pos hB s x) s x
    let R := max (linearGrowthRadius A B s x)
      (max (linearGrowthRadius A B t y) (linearGrowthRadius A B (t + s) x))
    have hRs : linearGrowthRadius A B s x ≤ R := le_max_left _ _
    have hRt : linearGrowthRadius A B t y ≤ R :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hRts : linearGrowthRadius A B (t + s) x ≤ R :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hR : 0 < R := (linearGrowthRadius_pos hB s x).trans_le hRs
    have h1 := cutoffFlow_apply_eq_of_ge hv hA hB hlin
      (linearGrowthRadius_pos hB (t + s) x) hR le_rfl hRts
    have h2 := cutoffFlow_apply_eq_of_ge hv hA hB hlin
      (linearGrowthRadius_pos hB s x) hR le_rfl hRs
    have h3 := cutoffFlow_apply_eq_of_ge hv hA hB hlin
      (linearGrowthRadius_pos hB t y) hR le_rfl hRt
    calc
      cutoffFlow v hv (linearGrowthRadius A B (t + s) x)
          (linearGrowthRadius_pos hB (t + s) x) (t + s) x
        = cutoffFlow v hv R hR (t + s) x := h1
      _ = cutoffFlow v hv R hR t (cutoffFlow v hv R hR s x) := (cutoffFlow v hv R hR).map_add t s x
      _ = cutoffFlow v hv R hR t y := by rw [← h2]
      _ = cutoffFlow v hv (linearGrowthRadius A B t y)
            (linearGrowthRadius_pos hB t y) t y := h3.symm
  map_zero' x := Flow.map_zero_apply _ x

/-- **Every orbit of `ODE.flowOfLinearGrowth` solves the differential equation** `γ' = v ∘ γ`
everywhere on `ℝ`. -/
theorem hasDerivAt_flowOfLinearGrowth
    (v : E → E) (hv : ContDiff ℝ ∞ v) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hlin : ∀ x : E, ‖v x‖ ≤ A * ‖x‖ + B) (x : E) (t : ℝ) :
    HasDerivAt (fun s ↦ flowOfLinearGrowth v hv hA hB hlin s x)
      (v (flowOfLinearGrowth v hv hA hB hlin t x)) t := by
  let T : ℝ := |t| + 1
  let R : ℝ := (‖x‖ + B * T) * Real.exp (A * T) + 1
  have hR : 0 < R := by
    have h1 : 0 ≤ ‖x‖ + B * T := add_nonneg (norm_nonneg _) (mul_nonneg hB (by positivity))
    have h2 : 0 ≤ (‖x‖ + B * T) * Real.exp (A * T) := mul_nonneg h1 (Real.exp_pos _).le
    linarith
  have hRad_s : ∀ s ∈ Metric.ball t 1, linearGrowthRadius A B s x ≤ R := by
    intro s hs
    have hs_lt : |s| < T := by
      have hdist : |s - t| < 1 := by simpa [Real.dist_eq] using hs
      have htri : |s| ≤ |s - t| + |t| := by
        simpa [sub_add_cancel] using abs_add_le (s - t) t
      linarith
    exact linearGrowthRadius_le_of_le hA hB hs_lt.le le_rfl
  have hev : (fun s ↦ flowOfLinearGrowth v hv hA hB hlin s x) =ᶠ[𝓝 t]
      (fun s ↦ cutoffFlow v hv R hR s x) := by
    filter_upwards [Metric.ball_mem_nhds t zero_lt_one] with s hs
    exact cutoffFlow_apply_eq_of_ge hv hA hB hlin
      (linearGrowthRadius_pos hB s x) hR le_rfl (hRad_s s hs)
  have ht_eq : flowOfLinearGrowth v hv hA hB hlin t x = cutoffFlow v hv R hR t x :=
    hev.eq_of_nhds
  have hv_eq : cutoffField v R hR (cutoffFlow v hv R hR t x) =
      v (flowOfLinearGrowth v hv hA hB hlin t x) := by
    rw [ht_eq]
    apply cutoffField_eq_of_norm_le v hR
    have h1 := cutoffFlow_norm_le hv hA hB hlin hR x t
    have h2 : (‖x‖ + B * |t|) * Real.exp (A * |t|) + 1 ≤ R :=
      hRad_s t (Metric.mem_ball_self zero_lt_one)
    linarith
  rw [← hv_eq]
  exact (TauCeti.hasDerivAt_flowOfLipschitz
    (cutoffField_lipschitzWith v hv R hR) x t).congr_of_eventuallyEq hev

/-- **Every orbit of `ODE.flowOfLinearGrowth` is a global integral curve** of `v`. -/
theorem isIntegralCurve_flowOfLinearGrowth
    (v : E → E) (hv : ContDiff ℝ ∞ v) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hlin : ∀ x : E, ‖v x‖ ≤ A * ‖x‖ + B) (x : E) :
    IsIntegralCurve (fun s ↦ flowOfLinearGrowth v hv hA hB hlin s x) fun _ y ↦ v y :=
  fun t ↦ hasDerivAt_flowOfLinearGrowth v hv hA hB hlin x t

/-- **Sharp two-sided a priori Grönwall bound** along any orbit of `ODE.flowOfLinearGrowth`. -/
theorem norm_flowOfLinearGrowth_le
    (v : E → E) (hv : ContDiff ℝ ∞ v) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hlin : ∀ x : E, ‖v x‖ ≤ A * ‖x‖ + B) (t : ℝ) (x : E) :
    ‖flowOfLinearGrowth v hv hA hB hlin t x‖ ≤ (‖x‖ + B * |t|) * Real.exp (A * |t|) := by
  have hcurve : IsIntegralCurveOn (fun s ↦ flowOfLinearGrowth v hv hA hB hlin s x)
      (fun _ y ↦ v y) (uIcc 0 t) :=
    (isIntegralCurve_flowOfLinearGrowth v hv hA hB hlin x).isIntegralCurveOn (uIcc 0 t)
  have h1 := norm_le_of_isIntegralCurveOn_uIcc hA hB hcurve hlin t right_mem_uIcc
  simpa using h1

/-- **Uniqueness on a time set**: any integral curve of `v` on a set containing `Set.uIcc 0 t`
agrees at `t` with `ODE.flowOfLinearGrowth` starting from `γ 0`. -/
theorem eq_flowOfLinearGrowth_of_isIntegralCurveOn
    (v : E → E) (hv : ContDiff ℝ ∞ v) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hlin : ∀ x : E, ‖v x‖ ≤ A * ‖x‖ + B)
    {γ : ℝ → E} {s : Set ℝ} (hγ : IsIntegralCurveOn γ (fun _ y ↦ v y) s)
    {t : ℝ} (hst : uIcc 0 t ⊆ s) :
    γ t = flowOfLinearGrowth v hv hA hB hlin t (γ 0) := by
  have hγ_uIcc := hγ.mono hst
  let R : ℝ := linearGrowthRadius A B t (γ 0)
  have hR : 0 < R := linearGrowthRadius_pos hB t (γ 0)
  have hγ_cut : IsIntegralCurveOn γ (fun _ y ↦ cutoffField v R hR y) (uIcc 0 t) := by
    intro τ hτ
    have hτ_abs := abs_le_of_mem_uIcc hτ
    have hnorm1 := norm_le_of_isIntegralCurveOn_uIcc hA hB hγ_uIcc hlin τ hτ
    have hnorm2 : (‖γ 0‖ + B * |τ|) * Real.exp (A * |τ|) + 1 ≤ R :=
      linearGrowthRadius_mono hA hB hτ_abs le_rfl
    have heq_v : cutoffField v R hR (γ τ) = v (γ τ) :=
      cutoffField_eq_of_norm_le v hR (by linarith)
    simpa [heq_v] using hγ_uIcc τ hτ
  exact TauCeti.eq_flowOfLipschitz_of_isIntegralCurveOn
    (cutoffField_lipschitzWith v hv R hR) hγ_cut le_rfl

/-- **Global uniqueness**: every global solution of `γ' = v ∘ γ` is an orbit of
`ODE.flowOfLinearGrowth` through `γ 0`. -/
theorem eq_flowOfLinearGrowth_of_hasDerivAt
    (v : E → E) (hv : ContDiff ℝ ∞ v) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hlin : ∀ x : E, ‖v x‖ ≤ A * ‖x‖ + B)
    {γ : ℝ → E} (hγ : ∀ t, HasDerivAt γ (v (γ t)) t) (t : ℝ) :
    γ t = flowOfLinearGrowth v hv hA hB hlin t (γ 0) :=
  eq_flowOfLinearGrowth_of_isIntegralCurveOn v hv hA hB hlin
    (fun s _ ↦ (hγ s).hasDerivWithinAt) (subset_univ _)

/-- **Equilibria of `ODE.flowOfLinearGrowth`**: a point `x` is fixed for all time if and only if
`v x = 0`. -/
@[simp]
theorem forall_flowOfLinearGrowth_eq_self_iff
    (v : E → E) (hv : ContDiff ℝ ∞ v) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hlin : ∀ x : E, ‖v x‖ ≤ A * ‖x‖ + B) (x : E) :
    (∀ t, flowOfLinearGrowth v hv hA hB hlin t x = x) ↔ v x = 0 := by
  refine ⟨fun h ↦ ?_, fun h t ↦ ?_⟩
  · have h1 : HasDerivAt (fun t ↦ flowOfLinearGrowth v hv hA hB hlin t x)
        (v (flowOfLinearGrowth v hv hA hB hlin 0 x)) 0 :=
      hasDerivAt_flowOfLinearGrowth v hv hA hB hlin x 0
    have h2 : HasDerivAt (fun t : ℝ ↦ flowOfLinearGrowth v hv hA hB hlin t x) 0 0 :=
      (hasDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq (.of_forall h)
    have h3 := h1.unique h2
    rwa [h 0] at h3
  · have hconst : ∀ s : ℝ, HasDerivAt (fun _ : ℝ ↦ x) (v ((fun _ : ℝ ↦ x) s)) s := fun s ↦ by
      simpa [h] using hasDerivAt_const s x
    simpa using (eq_flowOfLinearGrowth_of_hasDerivAt v hv hA hB hlin hconst t).symm

/-- **Independence of linear-growth constants**: two choices of linear-growth constants `(A, B)`
and `(A', B')` for the same smooth vector field `v` produce the exact same `Flow ℝ E`. -/
theorem flowOfLinearGrowth_congr
    (v : E → E) (hv : ContDiff ℝ ∞ v) {hv' : ContDiff ℝ ∞ v}
    {A B A' B' : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hlin : ∀ x : E, ‖v x‖ ≤ A * ‖x‖ + B)
    (hA' : 0 ≤ A') (hB' : 0 ≤ B') (hlin' : ∀ x : E, ‖v x‖ ≤ A' * ‖x‖ + B') :
    flowOfLinearGrowth v hv hA hB hlin = flowOfLinearGrowth v hv' hA' hB' hlin' := by
  refine Flow.ext fun t x ↦ ?_
  have hcurve : IsIntegralCurve (fun s ↦ flowOfLinearGrowth v hv' hA' hB' hlin' s x)
      (fun _ y ↦ v y) :=
    isIntegralCurve_flowOfLinearGrowth v hv' hA' hB' hlin' x
  have h := eq_flowOfLinearGrowth_of_hasDerivAt v hv hA hB hlin hcurve t
  simpa using h.symm

/-- **Integral equation** satisfied by every orbit of `ODE.flowOfLinearGrowth`. -/
theorem flowOfLinearGrowth_eq_add_integral
    (v : E → E) (hv : ContDiff ℝ ∞ v) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hlin : ∀ x : E, ‖v x‖ ≤ A * ‖x‖ + B) (t : ℝ) (x : E) :
    flowOfLinearGrowth v hv hA hB hlin t x =
      x + ∫ τ in (0 : ℝ)..t, v (flowOfLinearGrowth v hv hA hB hlin τ x) := by
  let R : ℝ := linearGrowthRadius A B t x
  have hR : 0 < R := linearGrowthRadius_pos hB t x
  have horbit : ∀ τ ∈ uIcc 0 t,
      flowOfLinearGrowth v hv hA hB hlin τ x = cutoffFlow v hv R hR τ x := by
    intro τ hτ
    have hτ_abs := abs_le_of_mem_uIcc hτ
    exact cutoffFlow_apply_eq_of_ge hv hA hB hlin
      (linearGrowthRadius_pos hB τ x) hR le_rfl
      (linearGrowthRadius_mono hA hB hτ_abs le_rfl)
  have hv_eq : EqOn (fun τ ↦ v (flowOfLinearGrowth v hv hA hB hlin τ x))
      (fun τ ↦ cutoffField v R hR (cutoffFlow v hv R hR τ x)) (uIcc 0 t) := by
    intro τ hτ
    dsimp only
    rw [horbit τ hτ, cutoffField_eq_along_orbit hv hA hB hlin hR le_rfl τ hτ]
  have h0 : flowOfLinearGrowth v hv hA hB hlin t x = cutoffFlow v hv R hR t x := rfl
  rw [h0, intervalIntegral.integral_congr hv_eq]
  change cutoffFlow v hv R hR t x =
    x + ∫ τ in (0 : ℝ)..t, cutoffField v R hR (cutoffFlow v hv R hR τ x)
  exact TauCeti.flowOfLipschitz_eq_add_integral
    (cutoffField_lipschitzWith v hv R hR) x t

end GlobalFlow

section Witnesses

/-- **Concrete linear-vector-field witness**: on `ℝ`, the smooth linear field `v x = -x` satisfies
`‖v x‖ ≤ 1 * ‖x‖ + 0` and its `ODE.flowOfLinearGrowth` equals `(t, x) ↦ Real.exp (-t) * x`. -/
theorem flowOfLinearGrowth_neg_id_witness :
    let v : ℝ → ℝ := fun x ↦ -x
    ∃ (hv : ContDiff ℝ ∞ v) (hlin : ∀ x : ℝ, ‖v x‖ ≤ 1 * ‖x‖ + 0),
      ∀ t x : ℝ, flowOfLinearGrowth v hv zero_le_one le_rfl hlin t x = Real.exp (-t) * x := by
  intro v
  have hv : ContDiff ℝ ∞ v := contDiff_id.neg
  have hlin : ∀ x : ℝ, ‖v x‖ ≤ 1 * ‖x‖ + 0 := fun x ↦ by simp [v]
  refine ⟨hv, hlin, fun t x ↦ ?_⟩
  let γ : ℝ → ℝ := fun s ↦ Real.exp (-s) * x
  have hγ : ∀ s : ℝ, HasDerivAt γ (v (γ s)) s := by
    intro s
    have hd : HasDerivAt (fun r : ℝ ↦ Real.exp (-r) * x)
        ((Real.exp (-s) * (-1)) * x) s :=
      ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).mul_const x
    convert hd using 1
    simp [v, γ]
  have heq := eq_flowOfLinearGrowth_of_hasDerivAt v hv zero_le_one le_rfl hlin hγ t
  simpa [γ] using heq.symm

private lemma abs_tanh_le_one (u : ℝ) : |Real.tanh u| ≤ 1 := by
  have hpos : 0 < Real.cosh u := Real.cosh_pos u
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos hpos, div_le_one hpos]
  rw [abs_le, Real.sinh_eq, Real.cosh_eq]
  have h1 : 0 < Real.exp (-u) := Real.exp_pos (-u)
  have h2 : 0 < Real.exp u := Real.exp_pos u
  constructor
  · linarith
  · linarith

private lemma quarter_le_tanh_of_mem_Icc {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    u / 4 ≤ Real.tanh u := by
  rw [Real.tanh_eq_sinh_div_cosh]
  have hcosh_pos : 0 < Real.cosh u := Real.cosh_pos u
  have hexp_neg : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu0)
  have hsinh : u / 2 ≤ Real.sinh u := by
    have h1 := Real.add_one_le_exp u
    rw [Real.sinh_eq]
    linarith
  have hcosh : Real.cosh u ≤ 2 := by
    have hneg_ge : (1 : ℝ) / 2 ≤ Real.exp (-u) := by
      linarith [Real.add_one_le_exp (-u)]
    have hprod : Real.exp u * Real.exp (-u) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hexp_pos_le : Real.exp u ≤ 2 := by nlinarith [Real.exp_pos u]
    rw [Real.cosh_eq]
    linarith
  rw [le_div_iff₀ hcosh_pos]
  nlinarith

/-- **Non-Lipschitz smooth linear-growth witness**: on `EuclideanSpace ℝ (Fin 2)`, the smooth
vector field `v(x, y) = (-x + tanh(x² - y²), -y)` satisfies global linear growth
`‖v p‖ ≤ 1 * ‖p‖ + 1`, fails to be globally Lipschitz on `ℝ²` (its partial derivative along
`x = y` grows linearly), and generates a global differentiable flow via `ODE.flowOfLinearGrowth`. -/
theorem flowOfLinearGrowth_nonLipschitz_witness :
    let v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun p ↦ WithLp.toLp 2 (fun i : Fin 2 ↦
        if i = 0 then -p 0 + Real.tanh (p 0 ^ 2 - p 1 ^ 2) else -p 1)
    ∃ (hv : ContDiff ℝ ∞ v) (hlin : ∀ p, ‖v p‖ ≤ 1 * ‖p‖ + 1),
      (¬ ∃ K : ℝ≥0, LipschitzWith K v) ∧
      ∀ p t, HasDerivAt (fun s ↦ flowOfLinearGrowth v hv zero_le_one zero_le_one hlin s p)
        (v (flowOfLinearGrowth v hv zero_le_one zero_le_one hlin t p)) t := by
  intro v
  have hcoord0 : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hcoord1 : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have htanh : ContDiff ℝ ∞ Real.tanh := by
    have heq : Real.tanh = fun u ↦ Real.sinh u / Real.cosh u := funext Real.tanh_eq_sinh_div_cosh
    rw [heq]
    exact Real.contDiff_sinh.div Real.contDiff_cosh (fun u ↦ (Real.cosh_pos u).ne')
  have hv : ContDiff ℝ ∞ v := by
    refine (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp ?_
    refine contDiff_pi.mpr fun i ↦ ?_
    fin_cases i
    · simpa using hcoord0.neg.add (htanh.comp ((hcoord0.pow 2).sub (hcoord1.pow 2)))
    · simpa using hcoord1.neg
  have hlin : ∀ p : EuclideanSpace ℝ (Fin 2), ‖v p‖ ≤ 1 * ‖p‖ + 1 := by
    intro p
    let w : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then Real.tanh (p 0 ^ 2 - p 1 ^ 2) else 0)
    have hv_eq : v p = -p + w := by
      ext i
      fin_cases i <;> simp [v, w]
    have hw_norm : ‖w‖ ≤ 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [w, ↓reduceIte, Fin.isValue, one_ne_zero, Real.norm_eq_abs,
        sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      have hsq : Real.tanh (p 0 ^ 2 - p 1 ^ 2) ^ 2 ≤ 1 := by
        nlinarith [abs_tanh_le_one (p 0 ^ 2 - p 1 ^ 2), abs_nonneg (Real.tanh (p 0 ^ 2 - p 1 ^ 2)),
          sq_abs (Real.tanh (p 0 ^ 2 - p 1 ^ 2))]
      calc
        Real.sqrt (Real.tanh (p 0 ^ 2 - p 1 ^ 2) ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hsq
        _ = 1 := Real.sqrt_one
    calc
      ‖v p‖ = ‖-p + w‖ := by rw [hv_eq]
      _ ≤ ‖-p‖ + ‖w‖ := norm_add_le _ _
      _ = ‖p‖ + ‖w‖ := by rw [norm_neg]
      _ ≤ 1 * ‖p‖ + 1 := by linarith
  refine ⟨hv, hlin, ?_,
    fun p t ↦ hasDerivAt_flowOfLinearGrowth v hv zero_le_one zero_le_one hlin p t⟩
  rintro ⟨K, hLip⟩
  let x : ℝ := 2 * (K : ℝ) + 4
  have hx0 : 0 ≤ x := by positivity
  let δ : ℝ := 1 / (4 * x + 2)
  have hδ_pos : 0 < δ := by positivity
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x + δ else x)
  let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x else x)
  have hpq : dist p q = δ := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [p, q, PiLp.sub_apply, ↓reduceIte, add_sub_cancel_left,
      Real.norm_eq_abs, abs_of_pos hδ_pos, one_ne_zero, sub_self, abs_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    exact Real.sqrt_sq hδ_pos.le
  let u : ℝ := 2 * x * δ + δ ^ 2
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 / 2 := by
    have hδ_le : δ ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hprod : (4 * x + 2) * δ = 1 := mul_div_cancel₀ 1 (by positivity)
    nlinarith
  have hdiff0 : (v p - v q) 0 = -δ + Real.tanh u := by
    simp [v, p, q, PiLp.sub_apply, u]
    ring_nf
  have hnorm_ge : u / 4 - δ ≤ ‖v p - v q‖ := by
    have hcomp : |(v p - v q) 0| ≤ ‖v p - v q‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v p - v q) (0 : Fin 2)
    have htanh_ge : u / 4 ≤ Real.tanh u := quarter_le_tanh_of_mem_Icc hu0 hu1
    have h1 : u / 4 - δ ≤ (v p - v q) 0 := by linarith [hdiff0]
    exact h1.trans ((le_abs_self _).trans hcomp)
  have hlip_bound := hLip.dist_le_mul p q
  rw [dist_eq_norm, hpq] at hlip_bound
  have hmul : (x / 2 - 1) * δ ≤ (K : ℝ) * δ := by
    have hu_ge : 2 * x * δ ≤ u := by dsimp [u]; linarith [sq_nonneg δ]
    nlinarith
  have hcontra : x / 2 - 1 ≤ (K : ℝ) := le_of_mul_le_mul_right hmul hδ_pos
  simp only [x] at hcontra
  linarith

end Witnesses

end ODE
