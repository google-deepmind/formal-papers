/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.HalfLine
public import PaperLib.Analysis.Sobolev.OneDimensionalHigher

import PaperLib.Analysis.ODE.LebesgueGronwall
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Assembly
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Classical
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Contraction
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Examples
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Iterated
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Seminorm
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Second-Order Hilbert Sobolev Theory on the Half-Line `(0, ∞)`

This module develops the one-dimensional `H²(0, ∞)` toolkit directly on the canonical `TauCeti`
Hilbert Sobolev carrier `TauCeti.Wkp volume TauCeti.W1p.halfLineOpens 2 2`:

1. Canonical projections `halfLineH2ToH1L`, `halfLineH2ValueL`, `halfLineH2DerivL`,
   `halfLineH2SecondDerivL`, `halfLineH2DerivToH1L`, and Pythagorean norm decomposition.
2. Continuous `C¹([0, ∞))` value and derivative representatives (`halfLineH2Val`,
   `halfLineH2Deriv`) with bounded trace functionals (`halfLineH2ValCLM`, `halfLineH2DerivCLM`),
   decay of both `u` and `u'` at `+∞`, classical `HasDerivWithinAt` on `[0, ∞)` and `HasDerivAt`
   on `(0, ∞)`, and FTC for `u'` and `u''`.
3. Constructors from compatible `H¹(0, ∞)` pairs (`halfLineH2MkOfH1Deriv`) and classical
   `C²(0, ∞)` functions (`ofHalfLineH2ContDiff`).
4. Half-line second-order integration by parts (`integral_secondDeriv_mul_halfLineEval` and the
   symmetric Green identity `integral_halfLine_sturm_green`).
5. Half-line Sturm–Liouville Cauchy uniqueness (`eq_zero_of_ae_secondDeriv_eq_mul_halfLine`) for
   `u'' = w * u` a.e. on `(0, ∞)` with locally integrable `w` and `u(0) = u'(0) = 0`.
6. Explicit `H²(0, ∞)` exponential witness `halfLineExpH2` (`x ↦ exp (-x)`).

## Main declarations

* `TauCeti.Wkp.halfLineH2ToH1L`, `TauCeti.Wkp.halfLineH2ValueL`, `TauCeti.Wkp.halfLineH2DerivL`,
  `TauCeti.Wkp.halfLineH2SecondDerivL`, `TauCeti.Wkp.halfLineH2DerivToH1L`,
  `TauCeti.Wkp.halfLineH2Val`, `TauCeti.Wkp.halfLineH2Deriv`, `TauCeti.Wkp.halfLineH2SecondDeriv`
* `TauCeti.Wkp.halfLineH2ValCLM`, `TauCeti.Wkp.halfLineH2DerivCLM`,
  `TauCeti.Wkp.tendsto_halfLineH2Val_atTop`, `TauCeti.Wkp.tendsto_halfLineH2Deriv_atTop`,
  `TauCeti.Wkp.hasDerivWithinAt_halfLineH2Val`, `TauCeti.Wkp.hasDerivAt_halfLineH2Val`
* `TauCeti.Wkp.halfLineH2MkOfH1Deriv`, `TauCeti.Wkp.ofHalfLineH2ContDiff`
* `TauCeti.Wkp.integral_secondDeriv_mul_halfLineEval`,
  `TauCeti.Wkp.integral_halfLine_sturm_green`,
  `TauCeti.Wkp.eq_zero_of_ae_secondDeriv_eq_mul_halfLine`
* `TauCeti.Wkp.halfLineExpH2`

## References

* Jaime Angulo Pava, Ramón G. Plaza, *Instability theory of kink and anti-kink profiles for the
  sine-Gordon equation on Josephson tricrystal boundaries*, arXiv:2104.09911 (2021) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff Distributions ENNReal InnerProductSpace Interval Topology

namespace TauCeti.Wkp

open TauCeti.W1p (halfLineOpens halfLineEval)

private lemma innerSL_apply_eq_of_real (L : ℝ →L[ℝ] ℝ) : innerSL ℝ (L 1) = L := by
  ext; simp

private lemma norm_apply_one_eq (L : ℝ →L[ℝ] ℝ) : ‖L 1‖ = ‖L‖ := by
  refine le_antisymm (by simpa only [norm_one, mul_one] using L.le_opNorm 1)
    (opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_)
  have hx : L x = x • L 1 := by simpa only [smul_eq_mul, mul_one] using L.map_smul x (1 : ℝ)
  rw [hx, smul_eq_mul, norm_mul, mul_comm]

/-! ### Canonical `H²(0, ∞)` projections and norm decomposition -/

/-- Canonical forgetful inclusion `H²(0, ∞) →L[ℝ] H¹(0, ∞)`. -/
@[expose] def halfLineH2ToH1L :
    Wkp (volume : Measure ℝ) halfLineOpens 2 2 →L[ℝ] W1p volume halfLineOpens 2 :=
  Wkp.firstOrderL 1

theorem halfLineH2ToH1L_def :
    halfLineH2ToH1L =
      Wkp.firstOrderL (mu := volume) (Omega := halfLineOpens) (p := 2) 1 := rfl

@[grind =]
theorem halfLineH2ToH1L_eq_lowerOrder (u : Wkp (volume : Measure ℝ) halfLineOpens 2 2) :
    halfLineH2ToH1L u = Wkp.lowerOrder 1 u := by
  rw [halfLineH2ToH1L_def, Wkp.firstOrderL_apply, Wkp.firstOrder_one]

/-- Canonical value projection `H²(0, ∞) →L[ℝ] L²(0, ∞)`. -/
@[expose] def halfLineH2ValueL :
    Wkp (volume : Measure ℝ) halfLineOpens 2 2 →L[ℝ]
      Lp ℝ 2 ((volume : Measure ℝ).restrict (halfLineOpens : Set ℝ)) :=
  W1p.value.comp halfLineH2ToH1L

theorem halfLineH2ValueL_def : halfLineH2ValueL = W1p.value.comp halfLineH2ToH1L := rfl

@[grind =]
theorem halfLineH2ValueL_apply (u : Wkp (volume : Measure ℝ) halfLineOpens 2 2) :
    halfLineH2ValueL u = W1p.value (halfLineH2ToH1L u) := by
  rw [halfLineH2ValueL_def, comp_apply]

/-- Canonical first-derivative projection `H²(0, ∞) →L[ℝ] L²(0, ∞)`. -/
@[expose] def halfLineH2DerivL :
    Wkp (volume : Measure ℝ) halfLineOpens 2 2 →L[ℝ]
      Lp ℝ 2 ((volume : Measure ℝ).restrict (halfLineOpens : Set ℝ)) :=
  W1p.gradient.comp halfLineH2ToH1L

theorem halfLineH2DerivL_def : halfLineH2DerivL = W1p.gradient.comp halfLineH2ToH1L := rfl

@[grind =]
theorem halfLineH2DerivL_apply (u : Wkp (volume : Measure ℝ) halfLineOpens 2 2) :
    halfLineH2DerivL u = W1p.gradient (halfLineH2ToH1L u) := by
  rw [halfLineH2DerivL_def, comp_apply]

/-- Canonical scalar second-derivative projection `H²(0, ∞) →L[ℝ] L²(0, ∞)`. -/
@[expose] def halfLineH2SecondDerivL :
    Wkp (volume : Measure ℝ) halfLineOpens 2 2 →L[ℝ]
      Lp ℝ 2 ((volume : Measure ℝ).restrict (halfLineOpens : Set ℝ)) :=
  ((apply ℝ ℝ (1 : ℝ)).compLpL 2
    ((volume : Measure ℝ).restrict (halfLineOpens : Set ℝ))).comp
    (Wkp.iteratedGradientL 1)

theorem halfLineH2SecondDerivL_def :
    halfLineH2SecondDerivL = ((apply ℝ ℝ (1 : ℝ)).compLpL 2
      ((volume : Measure ℝ).restrict (halfLineOpens : Set ℝ))).comp
      (Wkp.iteratedGradientL 1) := rfl

/-- Scalar weak second derivative function `u''(x)` for `u ∈ H²(0, ∞)`. -/
@[expose] def halfLineH2SecondDeriv (u : Wkp (volume : Measure ℝ) halfLineOpens 2 2) (x : ℝ) : ℝ :=
  halfLineH2SecondDerivL u x

theorem halfLineH2SecondDeriv_ae (u : Wkp (volume : Measure ℝ) halfLineOpens 2 2) :
    halfLineH2SecondDeriv u =ᵐ[volume.restrict (Ioi 0)]
      fun x ↦ Wkp.iteratedGradient 1 u x 1 := by
  rw [show halfLineH2SecondDeriv u = fun x ↦ halfLineH2SecondDerivL u x from rfl,
    halfLineH2SecondDerivL_def, comp_apply, Wkp.iteratedGradientL_apply]
  exact (apply ℝ ℝ (1 : ℝ)).coeFn_compLpL (Wkp.iteratedGradient 1 u)

theorem memLp_halfLineH2SecondDeriv (u : Wkp (volume : Measure ℝ) halfLineOpens 2 2) :
    MemLp (halfLineH2SecondDeriv u) 2 (volume.restrict (Ioi 0)) :=
  Lp.memLp (halfLineH2SecondDerivL u)

@[grind =]
theorem norm_halfLineH2SecondDerivL (u : Wkp (volume : Measure ℝ) halfLineOpens 2 2) :
    ‖halfLineH2SecondDerivL u‖ = ‖Wkp.iteratedGradient 1 u‖ := by
  rw [halfLineH2SecondDerivL_def, comp_apply, Wkp.iteratedGradientL_apply, Lp.norm_def, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [(apply ℝ ℝ (1 : ℝ)).coeFn_compLpL (Wkp.iteratedGradient 1 u)] with x hx
  rw [hx, apply_apply, norm_apply_one_eq]

/-- Exact Pythagorean decomposition `‖u‖_{H²}² = ‖u‖_{L²}² + ‖u'‖_{L²}² + ‖u''‖_{L²}²`. -/
theorem norm_sq_halfLineH2_eq (u : Wkp (volume : Measure ℝ) halfLineOpens 2 2) :
    ‖u‖ ^ 2 = ‖halfLineH2ValueL u‖ ^ 2 + ‖halfLineH2DerivL u‖ ^ 2 +
      ‖halfLineH2SecondDerivL u‖ ^ 2 := by
  rw [Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1 u,
    Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 0 (Wkp.lowerOrder 1 u),
    Wkp.lowerOrder_zero, Wkp.iteratedGradient_zero, ← norm_halfLineH2SecondDerivL,
    ← halfLineH2ToH1L_eq_lowerOrder, ← halfLineH2ValueL_apply, ← halfLineH2DerivL_apply]

private def halfLineH2DerivToH1Fun (u : Wkp (volume : Measure ℝ) halfLineOpens 2 2) :
    W1p volume halfLineOpens 2 :=
  let g := ((apply ℝ ℝ (1 : ℝ)).compLpL 2
    ((volume : Measure ℝ).restrict (halfLineOpens : Set ℝ))) (Wkp.iteratedGradient 1 u)
  W1p.mk (W1p.gradient (halfLineH2ToH1L u)) g <| by
    have hw := Wkp.hasWeakFDerivOn_iteratedGradient 0 u
    rw [Wkp.iteratedGradient_zero, ← halfLineH2ToH1L_eq_lowerOrder u] at hw
    refine hw.congr_ae_deriv ?_
    filter_upwards [(apply ℝ ℝ (1 : ℝ)).coeFn_compLpL (Wkp.iteratedGradient 1 u)] with x hx
    rw [hx, apply_apply]; exact (innerSL_apply_eq_of_real _).symm

private def halfLineH2DerivToH1LinearMap :
    Wkp (volume : Measure ℝ) halfLineOpens 2 2 →ₗ[ℝ] W1p volume halfLineOpens 2 where
  toFun := halfLineH2DerivToH1Fun
  map_add' u v := W1p.ext_value <| by
    have h1 : W1p.value (halfLineH2DerivToH1Fun (u + v)) = W1p.gradient (halfLineH2ToH1L (u + v)) :=
      W1p.value_mk _ _ _
    have h2 : W1p.value (halfLineH2DerivToH1Fun u + halfLineH2DerivToH1Fun v) =
        W1p.gradient (halfLineH2ToH1L u) + W1p.gradient (halfLineH2ToH1L v) := by
      rw [map_add]
      exact congrArg₂ (· + ·) (W1p.value_mk _ _ _) (W1p.value_mk _ _ _)
    rw [h1, h2, map_add, map_add]
  map_smul' c u := W1p.ext_value <| by
    have h1 : W1p.value (halfLineH2DerivToH1Fun (c • u)) = W1p.gradient (halfLineH2ToH1L (c • u)) :=
      W1p.value_mk _ _ _
    have h2 : W1p.value (c • halfLineH2DerivToH1Fun u) = c • W1p.gradient (halfLineH2ToH1L u) := by
      rw [map_smul]
      exact congrArg (c • ·) (W1p.value_mk _ _ _)
    rw [RingHom.id_apply, h1, h2, map_smul, map_smul]

private theorem norm_halfLineH2DerivToH1Fun_le (u : Wkp (volume : Measure ℝ) halfLineOpens 2 2) :
    ‖halfLineH2DerivToH1Fun u‖ ≤ ‖u‖ := by
  have hval : ‖W1p.value (halfLineH2DerivToH1Fun u)‖ = ‖halfLineH2DerivL u‖ := by
    rw [show W1p.value (halfLineH2DerivToH1Fun u) = W1p.gradient (halfLineH2ToH1L u) from
      W1p.value_mk _ _ _, halfLineH2DerivL_apply]
  have hgrad : ‖W1p.gradient (halfLineH2DerivToH1Fun u)‖ = ‖halfLineH2SecondDerivL u‖ := by
    rw [show W1p.gradient (halfLineH2DerivToH1Fun u) = halfLineH2SecondDerivL u from by
      rw [halfLineH2SecondDerivL_def, comp_apply, Wkp.iteratedGradientL_apply]
      exact W1p.gradient_mk _ _ _]
  have hsq : ‖halfLineH2DerivToH1Fun u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, hval, hgrad, norm_sq_halfLineH2_eq]
    nlinarith [sq_nonneg ‖halfLineH2ValueL u‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Canonical differentiation map `u ↦ (u', u'')` from `H²(0, ∞)` into `H¹(0, ∞)`. -/
def halfLineH2DerivToH1L :
    Wkp (volume : Measure ℝ) halfLineOpens 2 2 →L[ℝ] W1p volume halfLineOpens 2 :=
  LinearMap.mkContinuous halfLineH2DerivToH1LinearMap 1 fun u ↦ by
    rw [one_mul]; exact norm_halfLineH2DerivToH1Fun_le u

private lemma halfLineH2DerivToH1L_eq_fun (u : Wkp (volume : Measure ℝ) halfLineOpens 2 2) :
    halfLineH2DerivToH1L u = halfLineH2DerivToH1Fun u := by
  rw [halfLineH2DerivToH1L, LinearMap.mkContinuous_apply]; rfl

@[grind =]
theorem value_halfLineH2DerivToH1L (u : Wkp (volume : Measure ℝ) halfLineOpens 2 2) :
    W1p.value (halfLineH2DerivToH1L u) = halfLineH2DerivL u := by
  rw [halfLineH2DerivToH1L_eq_fun]
  exact (W1p.value_mk _ _ _).trans (halfLineH2DerivL_apply u).symm

@[grind =]
theorem gradient_halfLineH2DerivToH1L (u : Wkp (volume : Measure ℝ) halfLineOpens 2 2) :
    W1p.gradient (halfLineH2DerivToH1L u) = halfLineH2SecondDerivL u := by
  rw [halfLineH2DerivToH1L_eq_fun, halfLineH2SecondDerivL_def, comp_apply,
    Wkp.iteratedGradientL_apply]
  exact W1p.gradient_mk _ _ _

theorem norm_halfLineH2DerivToH1L_le (u : Wkp (volume : Measure ℝ) halfLineOpens 2 2) :
    ‖halfLineH2DerivToH1L u‖ ≤ ‖u‖ := by
  rw [halfLineH2DerivToH1L_eq_fun]
  exact norm_halfLineH2DerivToH1Fun_le u

/-! ### Continuous `C¹([0, ∞))` representatives, boundary traces, and decay at infinity -/

/-- Canonical continuous value representative on `[0, ∞)` of `u ∈ H²(0, ∞)` (zero on `(-∞, 0)`). -/
@[expose] def halfLineH2Val (u : Wkp (volume : Measure ℝ) halfLineOpens 2 2) (x : ℝ) : ℝ :=
  halfLineEval (halfLineH2ToH1L u) x

/-- Canonical continuous first-derivative representative on `[0, ∞)` of `u ∈ H²(0, ∞)`
(zero on `(-∞, 0)`). -/
@[expose] def halfLineH2Deriv (u : Wkp (volume : Measure ℝ) halfLineOpens 2 2) (x : ℝ) : ℝ :=
  halfLineEval (halfLineH2DerivToH1L u) x

theorem halfLineH2Val_def (u : Wkp (volume : Measure ℝ) halfLineOpens 2 2) (x : ℝ) :
    halfLineH2Val u x = halfLineEval (halfLineH2ToH1L u) x := rfl

theorem halfLineH2Deriv_def (u : Wkp (volume : Measure ℝ) halfLineOpens 2 2) (x : ℝ) :
    halfLineH2Deriv u x = halfLineEval (halfLineH2DerivToH1L u) x := rfl

theorem continuousOn_halfLineH2Val (u : Wkp (volume : Measure ℝ) halfLineOpens 2 2) :
    ContinuousOn (halfLineH2Val u) (Ici 0) :=
  W1p.continuousOn_halfLineEval (halfLineH2ToH1L u)

theorem continuousOn_halfLineH2Deriv (u : Wkp (volume : Measure ℝ) halfLineOpens 2 2) :
    ContinuousOn (halfLineH2Deriv u) (Ici 0) :=
  W1p.continuousOn_halfLineEval (halfLineH2DerivToH1L u)

theorem value_ae_eq_halfLineH2Val (u : Wkp (volume : Measure ℝ) halfLineOpens 2 2) :
    (Wkp.value 2 u : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)] halfLineH2Val u := by
  rw [← Wkp.value_lowerOrder_one u, ← halfLineH2ToH1L_eq_lowerOrder]
  exact W1p.value_ae_eq_halfLineEval (halfLineH2ToH1L u)

theorem gradient_ae_eq_halfLineH2Deriv (u : Wkp (volume : Measure ℝ) halfLineOpens 2 2) :
    (halfLineH2DerivL u : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)] halfLineH2Deriv u := by
  rw [← value_halfLineH2DerivToH1L u]
  exact W1p.value_ae_eq_halfLineEval (halfLineH2DerivToH1L u)

theorem halfLineH2SecondDeriv_ae_eq_gradient (u : Wkp (volume : Measure ℝ) halfLineOpens 2 2) :
    halfLineH2SecondDeriv u =ᵐ[volume.restrict (Ioi 0)]
      (W1p.gradient (halfLineH2DerivToH1L u) : ℝ → ℝ) := by
  rw [gradient_halfLineH2DerivToH1L u]; exact EventuallyEq.rfl

theorem tendsto_halfLineH2Val_atTop (u : Wkp (volume : Measure ℝ) halfLineOpens 2 2) :
    Tendsto (halfLineH2Val u) atTop (𝓝 0) :=
  W1p.tendsto_halfLineEval_atTop (halfLineH2ToH1L u)

theorem tendsto_halfLineH2Deriv_atTop (u : Wkp (volume : Measure ℝ) halfLineOpens 2 2) :
    Tendsto (halfLineH2Deriv u) atTop (𝓝 0) :=
  W1p.tendsto_halfLineEval_atTop (halfLineH2DerivToH1L u)

@[simp, grind =] theorem halfLineH2Val_zero (x : ℝ) : halfLineH2Val 0 x = 0 := by
  simp [halfLineH2Val_def]

@[grind =] theorem halfLineH2Val_add (u v : Wkp (volume : Measure ℝ) halfLineOpens 2 2)
    (x : ℝ) : halfLineH2Val (u + v) x = halfLineH2Val u x + halfLineH2Val v x := by
  simp [halfLineH2Val_def]

@[grind =] theorem halfLineH2Val_neg (u : Wkp (volume : Measure ℝ) halfLineOpens 2 2)
    (x : ℝ) : halfLineH2Val (-u) x = -halfLineH2Val u x := by
  simp [halfLineH2Val_def]

@[grind =] theorem halfLineH2Val_sub (u v : Wkp (volume : Measure ℝ) halfLineOpens 2 2)
    (x : ℝ) : halfLineH2Val (u - v) x = halfLineH2Val u x - halfLineH2Val v x := by
  simp [halfLineH2Val_def]

@[grind =] theorem halfLineH2Val_smul (c : ℝ)
    (u : Wkp (volume : Measure ℝ) halfLineOpens 2 2) (x : ℝ) :
    halfLineH2Val (c • u) x = c * halfLineH2Val u x := by
  simp [halfLineH2Val_def]

@[simp, grind =] theorem halfLineH2Deriv_zero (x : ℝ) : halfLineH2Deriv 0 x = 0 := by
  simp [halfLineH2Deriv_def]

@[grind =] theorem halfLineH2Deriv_add (u v : Wkp (volume : Measure ℝ) halfLineOpens 2 2)
    (x : ℝ) : halfLineH2Deriv (u + v) x = halfLineH2Deriv u x + halfLineH2Deriv v x := by
  simp [halfLineH2Deriv_def]

@[grind =] theorem halfLineH2Deriv_neg (u : Wkp (volume : Measure ℝ) halfLineOpens 2 2)
    (x : ℝ) : halfLineH2Deriv (-u) x = -halfLineH2Deriv u x := by
  simp [halfLineH2Deriv_def]

@[grind =] theorem halfLineH2Deriv_sub (u v : Wkp (volume : Measure ℝ) halfLineOpens 2 2)
    (x : ℝ) : halfLineH2Deriv (u - v) x = halfLineH2Deriv u x - halfLineH2Deriv v x := by
  simp [halfLineH2Deriv_def]

@[grind =] theorem halfLineH2Deriv_smul (c : ℝ)
    (u : Wkp (volume : Measure ℝ) halfLineOpens 2 2) (x : ℝ) :
    halfLineH2Deriv (c • u) x = c * halfLineH2Deriv u x := by
  simp [halfLineH2Deriv_def]

/-- Point evaluation `u ↦ u(x)` as a bounded linear functional `H²(0, ∞) →L[ℝ] ℝ`. -/
@[expose] def halfLineH2ValCLM (x : ℝ) (hx : 0 ≤ x) :
    Wkp (volume : Measure ℝ) halfLineOpens 2 2 →L[ℝ] ℝ :=
  (W1p.halfLineEvalCLM x hx).comp halfLineH2ToH1L

@[grind =] theorem halfLineH2ValCLM_apply (x : ℝ) (hx : 0 ≤ x)
    (u : Wkp (volume : Measure ℝ) halfLineOpens 2 2) :
    halfLineH2ValCLM x hx u = halfLineH2Val u x := rfl

/-- Derivative trace `u ↦ u'(x)` as a bounded linear functional `H²(0, ∞) →L[ℝ] ℝ`. -/
@[expose] def halfLineH2DerivCLM (x : ℝ) (hx : 0 ≤ x) :
    Wkp (volume : Measure ℝ) halfLineOpens 2 2 →L[ℝ] ℝ :=
  (W1p.halfLineEvalCLM x hx).comp halfLineH2DerivToH1L

@[grind =] theorem halfLineH2DerivCLM_apply (x : ℝ) (hx : 0 ≤ x)
    (u : Wkp (volume : Measure ℝ) halfLineOpens 2 2) :
    halfLineH2DerivCLM x hx u = halfLineH2Deriv u x := rfl

theorem halfLineH2Val_sub_eq_integral_deriv (u : Wkp (volume : Measure ℝ) halfLineOpens 2 2)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    halfLineH2Val u b - halfLineH2Val u a = ∫ t in a..b, halfLineH2Deriv u t := by
  rw [halfLineH2Val_def, halfLineH2Val_def,
    W1p.halfLineEval_sub_eq_integral_gradient (halfLineH2ToH1L u) ha hb]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp (gradient_ae_eq_halfLineH2Deriv u)]
    with t ht hmem
  rw [halfLineH2DerivL_apply] at ht
  exact ht ((mem_uIoc.mp hmem).elim (fun h ↦ ha.trans_lt h.1) (fun h ↦ hb.trans_lt h.1))

theorem halfLineH2Deriv_sub_eq_integral_secondDeriv (u : Wkp (volume : Measure ℝ) halfLineOpens 2 2)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    halfLineH2Deriv u b - halfLineH2Deriv u a = ∫ t in a..b, halfLineH2SecondDeriv u t := by
  rw [halfLineH2Deriv_def, halfLineH2Deriv_def,
    W1p.halfLineEval_sub_eq_integral_gradient (halfLineH2DerivToH1L u) ha hb]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp
      (halfLineH2SecondDeriv_ae_eq_gradient u)] with t ht hmem
  exact (ht ((mem_uIoc.mp hmem).elim (fun h ↦ ha.trans_lt h.1) (fun h ↦ hb.trans_lt h.1))).symm

/-- Classical differentiability of `halfLineH2Val u` within `[0, ∞)` at any `x ≥ 0`. -/
theorem hasDerivWithinAt_halfLineH2Val (u : Wkp (volume : Measure ℝ) halfLineOpens 2 2)
    {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt (halfLineH2Val u) (halfLineH2Deriv u x) (Ici 0) x := by
  have hR : (0 : ℝ) < x + 1 := by linarith
  have hc := continuousOn_halfLineH2Deriv u
  have hIcc_sub : Icc 0 (x + 1) ⊆ Ici 0 := fun _ ht ↦ ht.1
  let G : ℝ → ℝ := fun t ↦ halfLineH2Deriv u (projIcc 0 (x + 1) hR.le t)
  have hGcont : Continuous G :=
    (continuousOn_iff_continuous_domRestrict.mp (hc.mono hIcc_sub)).comp continuous_projIcc
  let F : ℝ → ℝ := fun t ↦ halfLineH2Val u 0 + ∫ r in (0 : ℝ)..t, G r
  have hprim : HasDerivWithinAt F (G x) (Ici 0) x :=
    ((intervalIntegral.integral_hasDerivAt_right (hGcont.intervalIntegrable 0 x)
      (hGcont.stronglyMeasurableAtFilter volume (𝓝 x)) hGcont.continuousAt).const_add
        (halfLineH2Val u 0)).hasDerivWithinAt
  have hmem : Icc 0 (x + 1) ∈ 𝓝[Ici (0 : ℝ)] x :=
    Filter.mem_of_superset (inter_mem_nhdsWithin (Ici (0 : ℝ)) (Iio_mem_nhds (lt_add_one x)))
      fun _ ht ↦ ⟨ht.1, ht.2.le⟩
  have hGx : G x = halfLineH2Deriv u x := by
    simp only [G, projIcc_of_mem hR.le ⟨hx, by linarith⟩]
  rw [← hGx]
  refine hprim.congr_of_eventuallyEq (Filter.eventually_of_mem hmem fun t ht ↦ ?_) ?_
  · have hint : ∫ r in (0 : ℝ)..t, G r = ∫ r in (0 : ℝ)..t, halfLineH2Deriv u r := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le ht.1] at hr
      simp only [G, projIcc_of_mem hR.le ⟨hr.1, hr.2.trans ht.2⟩]
    dsimp only [F]
    linarith [halfLineH2Val_sub_eq_integral_deriv u le_rfl ht.1]
  · have hint : ∫ r in (0 : ℝ)..x, G r = ∫ r in (0 : ℝ)..x, halfLineH2Deriv u r := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le hx] at hr
      simp only [G, projIcc_of_mem hR.le ⟨hr.1, hr.2.trans (by linarith)⟩]
    dsimp only [F]
    linarith [halfLineH2Val_sub_eq_integral_deriv u le_rfl hx]

/-- Classical differentiability of `halfLineH2Val u` at any interior point `x > 0`. -/
theorem hasDerivAt_halfLineH2Val (u : Wkp (volume : Measure ℝ) halfLineOpens 2 2)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (halfLineH2Val u) (halfLineH2Deriv u x) x :=
  (hasDerivWithinAt_halfLineH2Val u hx.le).hasDerivAt (Ici_mem_nhds hx)

/-! ### Constructors for `H²(0, ∞)` -/

/-- Assemble an `H²(0, ∞)` element from `u, v ∈ H¹(0, ∞)` with `W1p.value v = W1p.gradient u`. -/
def halfLineH2MkOfH1Deriv (u v : W1p volume halfLineOpens 2) (h : W1p.value v = W1p.gradient u) :
    Wkp (volume : Measure ℝ) halfLineOpens 2 2 :=
  let u' : Wkp (volume : Measure ℝ) halfLineOpens 2 1 := u
  let lift : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) := smulRightL ℝ ℝ ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)
  let D : Lp (IteratedGradient ℝ 1) 2 ((volume : Measure ℝ).restrict (halfLineOpens : Set ℝ)) :=
    lift.compLpL 2 _ (W1p.gradient v)
  Wkp.mk 0 u' D <| by
    rw [Wkp.iteratedGradient_zero u',
      show (u' : W1p volume halfLineOpens 2) = u from rfl, ← h]
    refine (W1p.hasWeakFDerivOn v).congr_ae_deriv ?_
    filter_upwards [lift.coeFn_compLpL (W1p.gradient v)] with x hx
    rw [hx]; ext; simp [lift]

@[grind =]
theorem halfLineH2ToH1L_halfLineH2MkOfH1Deriv (u v : W1p volume halfLineOpens 2)
    (h : W1p.value v = W1p.gradient u) :
    halfLineH2ToH1L (halfLineH2MkOfH1Deriv u v h) = u := by
  rw [halfLineH2ToH1L_eq_lowerOrder]
  exact Wkp.lowerOrder_mk 0 (u : Wkp volume halfLineOpens 2 1) _ _

@[simp, grind =]
theorem halfLineH2Val_halfLineH2MkOfH1Deriv (u v : W1p volume halfLineOpens 2)
    (h : W1p.value v = W1p.gradient u) (x : ℝ) :
    halfLineH2Val (halfLineH2MkOfH1Deriv u v h) x = halfLineEval u x := by
  rw [halfLineH2Val_def, halfLineH2ToH1L_halfLineH2MkOfH1Deriv]

@[simp, grind =]
theorem halfLineH2Deriv_halfLineH2MkOfH1Deriv (u v : W1p volume halfLineOpens 2)
    (h : W1p.value v = W1p.gradient u) (x : ℝ) :
    halfLineH2Deriv (halfLineH2MkOfH1Deriv u v h) x = halfLineEval v x := by
  have heq : halfLineH2DerivToH1L (halfLineH2MkOfH1Deriv u v h) = v := by
    apply W1p.ext_value
    rw [value_halfLineH2DerivToH1L, halfLineH2DerivL_apply,
      halfLineH2ToH1L_halfLineH2MkOfH1Deriv, ← h]
  rw [halfLineH2Deriv_def, heq]

theorem halfLineH2SecondDeriv_halfLineH2MkOfH1Deriv_ae (u v : W1p volume halfLineOpens 2)
    (h : W1p.value v = W1p.gradient u) :
    halfLineH2SecondDeriv (halfLineH2MkOfH1Deriv u v h) =ᵐ[volume.restrict (Ioi 0)]
      (W1p.gradient v : ℝ → ℝ) := by
  have heq : halfLineH2DerivToH1L (halfLineH2MkOfH1Deriv u v h) = v := by
    apply W1p.ext_value
    rw [value_halfLineH2DerivToH1L, halfLineH2DerivL_apply,
      halfLineH2ToH1L_halfLineH2MkOfH1Deriv, ← h]
  filter_upwards [halfLineH2SecondDeriv_ae_eq_gradient (halfLineH2MkOfH1Deriv u v h)] with x hx
  rw [hx, heq]

/-- Classical `C²(0, ∞) ∩ C¹([0, ∞))` constructor for `H²(0, ∞)`. -/
def ofHalfLineH2ContDiff {f f' f'' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hf'_cont : ContinuousOn f' (Ici 0))
    (hf_lp : MemLp f 2 (volume.restrict (Ioi 0)))
    (hf'_lp : MemLp f' 2 (volume.restrict (Ioi 0)))
    (hf''_lp : MemLp f'' 2 (volume.restrict (Ioi 0)))
    (hftc₁ : ∀ a b, 0 ≤ a → a ≤ b → f b - f a = ∫ t in a..b, f' t)
    (hftc₂ : ∀ a b, 0 ≤ a → a ≤ b → f' b - f' a = ∫ t in a..b, f'' t) :
    Wkp (volume : Measure ℝ) halfLineOpens 2 2 :=
  let u := W1p.ofHalfLineFTC hf_cont hf_lp hf'_lp hftc₁
  let v := W1p.ofHalfLineFTC hf'_cont hf'_lp hf''_lp hftc₂
  have hv_eq : W1p.value v = W1p.gradient u := by
    apply Lp.ext
    exact (W1p.value_ofHalfLineFTC_ae hf'_cont hf'_lp hf''_lp hftc₂).trans
      (W1p.gradient_ofHalfLineFTC_ae hf_cont hf_lp hf'_lp hftc₁).symm
  halfLineH2MkOfH1Deriv u v hv_eq

private theorem ofHalfLineH2ContDiff_def {f f' f'' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hf'_cont : ContinuousOn f' (Ici 0))
    (hf_lp : MemLp f 2 (volume.restrict (Ioi 0)))
    (hf'_lp : MemLp f' 2 (volume.restrict (Ioi 0)))
    (hf''_lp : MemLp f'' 2 (volume.restrict (Ioi 0)))
    (hftc₁ : ∀ a b, 0 ≤ a → a ≤ b → f b - f a = ∫ t in a..b, f' t)
    (hftc₂ : ∀ a b, 0 ≤ a → a ≤ b → f' b - f' a = ∫ t in a..b, f'' t) :
    ofHalfLineH2ContDiff hf_cont hf'_cont hf_lp hf'_lp hf''_lp hftc₁ hftc₂ =
      halfLineH2MkOfH1Deriv (W1p.ofHalfLineFTC hf_cont hf_lp hf'_lp hftc₁)
        (W1p.ofHalfLineFTC hf'_cont hf'_lp hf''_lp hftc₂) (by
          apply Lp.ext
          exact (W1p.value_ofHalfLineFTC_ae hf'_cont hf'_lp hf''_lp hftc₂).trans
            (W1p.gradient_ofHalfLineFTC_ae hf_cont hf_lp hf'_lp hftc₁).symm) := rfl

theorem halfLineH2Val_ofHalfLineH2ContDiff {f f' f'' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hf'_cont : ContinuousOn f' (Ici 0))
    (hf_lp : MemLp f 2 (volume.restrict (Ioi 0)))
    (hf'_lp : MemLp f' 2 (volume.restrict (Ioi 0)))
    (hf''_lp : MemLp f'' 2 (volume.restrict (Ioi 0)))
    (hftc₁ : ∀ a b, 0 ≤ a → a ≤ b → f b - f a = ∫ t in a..b, f' t)
    (hftc₂ : ∀ a b, 0 ≤ a → a ≤ b → f' b - f' a = ∫ t in a..b, f'' t)
    {x : ℝ} (hx : 0 ≤ x) :
    halfLineH2Val (ofHalfLineH2ContDiff hf_cont hf'_cont hf_lp hf'_lp hf''_lp hftc₁ hftc₂) x =
      f x := by
  rw [ofHalfLineH2ContDiff_def, halfLineH2Val_halfLineH2MkOfH1Deriv]
  exact W1p.halfLineEval_ofHalfLineFTC hf_cont hf_lp hf'_lp hftc₁ hx

theorem halfLineH2Deriv_ofHalfLineH2ContDiff {f f' f'' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hf'_cont : ContinuousOn f' (Ici 0))
    (hf_lp : MemLp f 2 (volume.restrict (Ioi 0)))
    (hf'_lp : MemLp f' 2 (volume.restrict (Ioi 0)))
    (hf''_lp : MemLp f'' 2 (volume.restrict (Ioi 0)))
    (hftc₁ : ∀ a b, 0 ≤ a → a ≤ b → f b - f a = ∫ t in a..b, f' t)
    (hftc₂ : ∀ a b, 0 ≤ a → a ≤ b → f' b - f' a = ∫ t in a..b, f'' t)
    {x : ℝ} (hx : 0 ≤ x) :
    halfLineH2Deriv (ofHalfLineH2ContDiff hf_cont hf'_cont hf_lp hf'_lp hf''_lp hftc₁ hftc₂) x =
      f' x := by
  rw [ofHalfLineH2ContDiff_def, halfLineH2Deriv_halfLineH2MkOfH1Deriv]
  exact W1p.halfLineEval_ofHalfLineFTC hf'_cont hf'_lp hf''_lp hftc₂ hx

theorem halfLineH2SecondDeriv_ofHalfLineH2ContDiff_ae {f f' f'' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hf'_cont : ContinuousOn f' (Ici 0))
    (hf_lp : MemLp f 2 (volume.restrict (Ioi 0)))
    (hf'_lp : MemLp f' 2 (volume.restrict (Ioi 0)))
    (hf''_lp : MemLp f'' 2 (volume.restrict (Ioi 0)))
    (hftc₁ : ∀ a b, 0 ≤ a → a ≤ b → f b - f a = ∫ t in a..b, f' t)
    (hftc₂ : ∀ a b, 0 ≤ a → a ≤ b → f' b - f' a = ∫ t in a..b, f'' t) :
    halfLineH2SecondDeriv
      (ofHalfLineH2ContDiff hf_cont hf'_cont hf_lp hf'_lp hf''_lp hftc₁ hftc₂) =ᵐ[
        volume.restrict (Ioi 0)] f'' := by
  rw [ofHalfLineH2ContDiff_def]
  exact (halfLineH2SecondDeriv_halfLineH2MkOfH1Deriv_ae _ _ _).trans
    (W1p.gradient_ofHalfLineFTC_ae hf'_cont hf'_lp hf''_lp hftc₂)

/-! ### Half-line second-order integration by parts and Cauchy uniqueness -/

/-- **Second-order half-line integration by parts**: for `u ∈ H²(0, ∞)` and `φ ∈ H¹(0, ∞)`,
`∫_{Ioi 0} u'' φ = -u'(0) φ(0) - ∫_{Ioi 0} u' φ'`. -/
theorem integral_secondDeriv_mul_halfLineEval
    (u : Wkp (volume : Measure ℝ) halfLineOpens 2 2) (φ : W1p volume halfLineOpens 2) :
    ∫ x in Ioi (0 : ℝ), halfLineH2SecondDeriv u x * halfLineEval φ x =
      -halfLineH2Deriv u 0 * halfLineEval φ 0 -
        ∫ x in Ioi (0 : ℝ), halfLineH2Deriv u x * (W1p.gradient φ : ℝ → ℝ) x := by
  have h1 := W1p.integral_halfLineEval_mul_gradient (halfLineH2DerivToH1L u) φ
  have hlhs : ∫ x in Ioi (0 : ℝ), halfLineH2SecondDeriv u x * halfLineEval φ x =
      ∫ x in Ioi (0 : ℝ), (W1p.gradient (halfLineH2DerivToH1L u) : ℝ → ℝ) x *
        halfLineEval φ x :=
    MeasureTheory.integral_congr_ae ((halfLineH2SecondDeriv_ae_eq_gradient u).mono fun _ hx ↦ by
      dsimp only; rw [hx])
  have hrhs : ∫ x in Ioi (0 : ℝ), halfLineH2Deriv u x * (W1p.gradient φ : ℝ → ℝ) x =
      ∫ x in Ioi (0 : ℝ), halfLineEval (halfLineH2DerivToH1L u) x * (W1p.gradient φ : ℝ → ℝ) x :=
    rfl
  rw [hlhs, hrhs, halfLineH2Deriv_def]; linarith

/-- **Symmetric Green identity on `(0, ∞)`**: for `u, v ∈ H²(0, ∞)`,
`∫_{Ioi 0} (-u'' v + u v'') = u'(0) v(0) - u(0) v'(0)`. -/
theorem integral_halfLine_sturm_green (u v : Wkp (volume : Measure ℝ) halfLineOpens 2 2) :
    ∫ x in Ioi (0 : ℝ), (-halfLineH2SecondDeriv u x * halfLineH2Val v x +
        halfLineH2Val u x * halfLineH2SecondDeriv v x) =
      halfLineH2Deriv u 0 * halfLineH2Val v 0 - halfLineH2Val u 0 * halfLineH2Deriv v 0 := by
  have hu := integral_secondDeriv_mul_halfLineEval u (halfLineH2ToH1L v)
  have hv := integral_secondDeriv_mul_halfLineEval v (halfLineH2ToH1L u)
  have hiu : IntegrableOn (fun x ↦ -halfLineH2SecondDeriv u x * halfLineH2Val v x) (Ioi 0)
      volume :=
    (memLp_halfLineH2SecondDeriv u).neg.integrable_mul
      ((Lp.memLp (W1p.value (halfLineH2ToH1L v))).ae_eq (W1p.value_ae_eq_halfLineEval _))
  have hiv : IntegrableOn (fun x ↦ halfLineH2Val u x * halfLineH2SecondDeriv v x) (Ioi 0)
      volume :=
    ((Lp.memLp (W1p.value (halfLineH2ToH1L u))).ae_eq
      (W1p.value_ae_eq_halfLineEval _)).integrable_mul (memLp_halfLineH2SecondDeriv v)
  have hcomm_deriv :
      ∫ x in Ioi (0 : ℝ), halfLineH2Deriv u x * (W1p.gradient (halfLineH2ToH1L v) : ℝ → ℝ) x =
      ∫ x in Ioi (0 : ℝ), halfLineH2Deriv v x * (W1p.gradient (halfLineH2ToH1L u) : ℝ → ℝ) x := by
    have hcongr1 :
        ∫ x in Ioi (0 : ℝ), halfLineH2Deriv u x * (W1p.gradient (halfLineH2ToH1L v) : ℝ → ℝ) x =
        ∫ x in Ioi (0 : ℝ), halfLineH2Deriv u x * halfLineH2Deriv v x := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [gradient_ae_eq_halfLineH2Deriv v] with x hx
      rw [halfLineH2DerivL_apply] at hx; rw [hx]
    have hcongr2 :
        ∫ x in Ioi (0 : ℝ), halfLineH2Deriv v x * (W1p.gradient (halfLineH2ToH1L u) : ℝ → ℝ) x =
        ∫ x in Ioi (0 : ℝ), halfLineH2Deriv u x * halfLineH2Deriv v x := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [gradient_ae_eq_halfLineH2Deriv u] with x hx
      rw [halfLineH2DerivL_apply] at hx; rw [hx, mul_comm]
    exact hcongr1.trans hcongr2.symm
  have hv' : ∫ x in Ioi (0 : ℝ), halfLineH2Val u x * halfLineH2SecondDeriv v x =
      -halfLineH2Deriv v 0 * halfLineH2Val u 0 -
        ∫ x in Ioi (0 : ℝ), halfLineH2Deriv v x * (W1p.gradient (halfLineH2ToH1L u) : ℝ → ℝ) x := by
    have hcomm : ∫ x in Ioi (0 : ℝ), halfLineH2Val u x * halfLineH2SecondDeriv v x =
        ∫ x in Ioi (0 : ℝ), halfLineH2SecondDeriv v x * halfLineEval (halfLineH2ToH1L u) x :=
      MeasureTheory.integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)
    rw [hcomm, hv]; rfl
  have hadd : ∫ x in Ioi (0 : ℝ), (-halfLineH2SecondDeriv u x * halfLineH2Val v x +
        halfLineH2Val u x * halfLineH2SecondDeriv v x) =
      (∫ x in Ioi (0 : ℝ), -halfLineH2SecondDeriv u x * halfLineH2Val v x) +
        ∫ x in Ioi (0 : ℝ), halfLineH2Val u x * halfLineH2SecondDeriv v x :=
    integral_add hiu hiv
  have hneg : ∫ x in Ioi (0 : ℝ), -halfLineH2SecondDeriv u x * halfLineH2Val v x =
      -(∫ x in Ioi (0 : ℝ), halfLineH2SecondDeriv u x * halfLineEval (halfLineH2ToH1L v) x) := by
    simp_rw [neg_mul]; exact integral_neg _
  rw [hadd, hneg, hu, hv', hcomm_deriv]
  change -(-halfLineH2Deriv u 0 * halfLineH2Val v 0 - _) +
      (-halfLineH2Deriv v 0 * halfLineH2Val u 0 - _) = _
  ring

private lemma eq_zero_on_Icc_of_coupled_integral_le_halfLine {b : ℝ} (hb : 0 < b)
    {A B w : ℝ → ℝ} (hA_cont : ContinuousOn A (Icc 0 b)) (hB_cont : ContinuousOn B (Icc 0 b))
    (hA_nn : ∀ t, 0 ≤ A t) (hB_nn : ∀ t, 0 ≤ B t) (hw : IntegrableOn w (Ioo 0 b) volume)
    (hA_le : ∀ t ∈ Ioo 0 b, A t ≤ ∫ s in Ioo 0 t, B s)
    (hB_le : ∀ t ∈ Ioo 0 b, B t ≤ ∫ s in Ioo 0 t, |w s| * A s) :
    ∀ x ∈ Icc 0 b, A x = 0 := by
  let E : ℝ → ℝ := fun t ↦ A t + B t
  let W : ℝ → ℝ := fun s ↦ 1 + |w s|
  have hW : IntegrableOn W (Ioo 0 b) volume := (integrableOn_const (by simp)).add hw.abs
  have hE_cont : ContinuousOn E (Icc 0 b) := hA_cont.add hB_cont
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hE_cont
  have hE_bdd : ∃ C, ∀ᵐ t ∂volume.restrict (Ioo 0 b), E t ≤ C :=
    ⟨M, (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
      (le_abs_self _).trans (by simpa using hM t (Ioo_subset_Icc_self ht))⟩
  have hineq : ∀ᵐ t ∂volume.restrict (Ioo 0 b), E t ≤ ∫ s in Ioo 0 t, W s * E s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hsub : Ioo 0 t ⊆ Ioo 0 b := Ioo_subset_Ioo_right ht.2.le
    have hiB : IntegrableOn B (Ioo 0 t) volume :=
      (hB_cont.integrableOn_compact isCompact_Icc).mono_set (hsub.trans Ioo_subset_Icc_self)
    obtain ⟨CA, hCA⟩ := isCompact_Icc.exists_bound_of_continuousOn hA_cont
    have hiwA : IntegrableOn (fun s ↦ |w s| * A s) (Ioo 0 t) volume :=
      (hw.mono_set hsub).abs.mul_bdd
        ((hA_cont.mono (hsub.trans Ioo_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioo)
        ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ hCA s (Ioo_subset_Icc_self (hsub hs)))
    obtain ⟨CE, hCE⟩ := isCompact_Icc.exists_bound_of_continuousOn hE_cont
    have hiWE : IntegrableOn (fun s ↦ W s * E s) (Ioo 0 t) volume :=
      (hW.mono_set hsub).mul_bdd
        ((hE_cont.mono (hsub.trans Ioo_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioo)
        ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ hCE s (Ioo_subset_Icc_self (hsub hs)))
    refine (add_le_add (hA_le t ht) (hB_le t ht)).trans (Eq.trans_le (integral_add hiB hiwA).symm
      (integral_mono_ae (hiB.add hiwA) hiWE (Eventually.of_forall fun s ↦ ?_)))
    dsimp [W, E]; nlinarith [abs_nonneg (w s), hA_nn s, hB_nn s]
  have hae0 := MeasureTheory.ae_eq_zero_of_ae_le_setIntegral
    (Eventually.of_forall fun t ↦ add_nonneg (hA_nn t) (hB_nn t)) hE_bdd hW hineq
  rw [restrict_Ioo_eq_restrict_Icc] at hae0
  have hEq0 := Measure.eqOn_Icc_of_ae_eq volume hb.ne hae0 hE_cont continuousOn_const
  exact fun x hx ↦ by have hx0 : A x + B x = 0 := hEq0 hx; linarith [hA_nn x, hB_nn x]

/-- **Half-line Sturm–Liouville Cauchy uniqueness**: if `u ∈ H²(0, ∞)` satisfies `u'' = w * u` a.e.
on `(0, ∞)` with `w` locally integrable on `[0, ∞)` and `u(0) = u'(0) = 0`, then `u = 0`. -/
theorem eq_zero_of_ae_secondDeriv_eq_mul_halfLine
    {u : Wkp (volume : Measure ℝ) halfLineOpens 2 2} {w : ℝ → ℝ}
    (hw : ∀ R : ℝ, 0 < R → IntegrableOn w (Ioo 0 R) volume)
    (heq : halfLineH2SecondDeriv u =ᵐ[volume.restrict (Ioi 0)]
      fun t ↦ w t * halfLineH2Val u t)
    (hu0 : halfLineH2Val u 0 = 0) (hd0 : halfLineH2Deriv u 0 = 0) : u = 0 := by
  have habs : ∀ᵐ t ∂volume.restrict (Ioi 0),
      |halfLineH2SecondDeriv u t| ≤ |w t| * |halfLineH2Val u t| :=
    heq.mono fun t ht ↦ by dsimp only at ht ⊢; rw [ht, abs_mul]
  have hval0 : ∀ x : ℝ, 0 ≤ x → halfLineH2Val u x = 0 := fun x hx ↦ by
    let R : ℝ := x + 1
    have hR : 0 < R := by linarith
    have hcontA_raw : ContinuousOn (halfLineH2Val u) (Icc 0 R) :=
      (continuousOn_halfLineH2Val u).mono Icc_subset_Ici_self
    have hcontA : ContinuousOn (fun t ↦ |halfLineH2Val u t|) (Icc 0 R) := hcontA_raw.abs
    have hcontB : ContinuousOn (fun t ↦ |halfLineH2Deriv u t|) (Icc 0 R) :=
      ((continuousOn_halfLineH2Deriv u).mono Icc_subset_Ici_self).abs
    have h0 := eq_zero_on_Icc_of_coupled_integral_le_halfLine hR hcontA hcontB
      (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _) (hw R hR)
      (fun t ht ↦ by
        have hftc := halfLineH2Val_sub_eq_integral_deriv u le_rfl ht.1.le
        rw [hu0, sub_zero, intervalIntegral.integral_of_le ht.1.le,
          integral_Ioc_eq_integral_Ioo] at hftc
        rw [hftc]; exact MeasureTheory.abs_integral_le_integral_abs)
      (fun t ht ↦ by
        have hsub : Ioo 0 t ⊆ Ioi 0 := fun _ h ↦ h.1
        have hsubR : Ioo 0 t ⊆ Ioo 0 R := Ioo_subset_Ioo_right ht.2.le
        have hftc := halfLineH2Deriv_sub_eq_integral_secondDeriv u le_rfl ht.1.le
        rw [hd0, sub_zero, intervalIntegral.integral_of_le ht.1.le,
          integral_Ioc_eq_integral_Ioo] at hftc
        rw [hftc]
        have hi2 : IntegrableOn (halfLineH2SecondDeriv u) (Ioo 0 t) volume := by
          have : IsFiniteMeasure (volume.restrict (Ioo 0 t)) :=
            Real.isFiniteMeasure_restrict_Ioo 0 t
          exact ((memLp_halfLineH2SecondDeriv u).mono_measure
            (Measure.restrict_mono hsub le_rfl)).integrable one_le_two
        obtain ⟨CA, hCA⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontA_raw
        have hiwA : IntegrableOn (fun s ↦ |w s| * |halfLineH2Val u s|) (Ioo 0 t) volume :=
          ((hw R hR).mono_set hsubR).abs.mul_bdd
            ((hcontA.mono (hsubR.trans Ioo_subset_Icc_self)).aestronglyMeasurable
              measurableSet_Ioo)
            ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
              rw [Real.norm_eq_abs, abs_abs]
              simpa [Real.norm_eq_abs] using hCA s (Ioo_subset_Icc_self (hsubR hs)))
        exact MeasureTheory.abs_integral_le_integral_abs.trans
          (integral_mono_ae hi2.abs hiwA (ae_mono (Measure.restrict_mono hsub le_rfl) habs)))
    exact abs_eq_zero.mp (h0 x ⟨hx, by linarith⟩)
  apply Wkp.ext 2; apply Lp.ext
  rw [← Wkp.valueL_apply 2 0, map_zero]
  filter_upwards [value_ae_eq_halfLineH2Val u,
    Lp.coeFn_zero ℝ 2 (volume.restrict (halfLineOpens : Set ℝ)),
    ae_restrict_mem measurableSet_Ioi] with t ht h0 htIoi
  rw [ht, hval0 t (mem_Ioi.mp htIoi).le]; exact h0.symm

/-! ### Explicit `H²(0, ∞)` witness `exp (-x)` -/

private lemma memLp_exp_neg_Ioi_h2 :
    MemLp (fun x : ℝ ↦ Real.exp (-x)) 2 (volume.restrict (Ioi 0)) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  have heq : (fun x : ℝ ↦ (Real.exp (-x)) ^ 2) = fun x : ℝ ↦ Real.exp (-2 * x) := by
    ext x; rw [sq, ← Real.exp_add]; ring_nf
  rw [heq]
  exact integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0

/-- The explicit nontrivial Sobolev witness `x ↦ exp (-x)` in `H²(0, ∞)`. -/
def halfLineExpH2 : Wkp (volume : Measure ℝ) halfLineOpens 2 2 :=
  ofHalfLineH2ContDiff (f := fun x ↦ Real.exp (-x)) (f' := fun x ↦ -Real.exp (-x))
    (f'' := fun x ↦ Real.exp (-x))
    (by fun_prop) (by fun_prop) memLp_exp_neg_Ioi_h2 (MemLp.neg memLp_exp_neg_Ioi_h2)
    memLp_exp_neg_Ioi_h2
    (fun a b _ _ ↦ (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ Real.exp (-x)) (f' := fun x : ℝ ↦ -Real.exp (-x))
      (fun x _ ↦ by simpa using (hasDerivAt_neg x).exp)
      (Continuous.intervalIntegrable (by fun_prop) a b)).symm)
    (fun a b _ _ ↦ (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ -Real.exp (-x)) (f' := fun x : ℝ ↦ Real.exp (-x))
      (fun x _ ↦ by convert (hasDerivAt_neg x).exp.neg using 1; ring)
      (Continuous.intervalIntegrable (by fun_prop) a b)).symm)

theorem halfLineExpH2_ne_zero : halfLineExpH2 ≠ 0 := fun h ↦ by
  have hv := congrArg (fun u ↦ halfLineH2Val u 0) h
  have h1 : halfLineH2Val halfLineExpH2 0 = 1 := by
    rw [halfLineExpH2, halfLineH2Val_ofHalfLineH2ContDiff _ _ _ _ _ _ _ le_rfl]; simp
  rw [h1, halfLineH2Val_zero] at hv
  norm_num at hv

end TauCeti.Wkp
