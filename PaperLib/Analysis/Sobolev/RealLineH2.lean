/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Function.Holder
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent
public import TauCeti.Analysis.Sobolev.W1p.HolderEmbedding
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.MeasureTheory.Function.Lp.BoundedContinuous
public import TauCeti.MeasureTheory.Function.Lp.CastMeasure

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Analysis.InnerProductSpace.LinearPMap.AdjointComp
import TauCeti.Analysis.Sobolev.W1p.SupercriticalMultiplication

/-!
# Whole-Line One-Dimensional Sobolev Theory `H¹(ℝ)` and `H²(ℝ)`

Canonical infrastructure for the whole-line one-dimensional Hilbert Sobolev spaces
`H¹(ℝ) = TauCeti.W1p (volume : Measure ℝ) ⊤ 2` and
`H²(ℝ) = TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 2`:

1. Canonical projection/differentiation CLMs (`h1ValueL`, `h1DerivL`, `h2ToH1L`, `h2ValueL`,
   `h2DerivL`, `h2SecondDerivL`, `h2DerivToH1L`, `h2MkOfH1Deriv`) and `L^∞(ℝ)` Sobolev embeddings
   (`h1ToLInftyL`, `h2ToLInftyL`, `h2DerivToLInftyL`) via `TauCeti.W1p.morreyEmbedding`.
2. Bilinear `L^∞` multiplication CLMs `lpInftyMulL2` and `lpInftyMulInfty` of norm `≤ 1`.
3. Whole-line integration by parts (`inner_h1DerivL_eq_neg_inner`,
   `inner_h2SecondDerivL_eq_neg_inner`, `inner_h2SecondDerivL_self`) and smooth constructor
   `h2OfContDiff`.
4. Closed self-adjoint nonnegative Laplacian `-d²/dx²` (`realLineNegLaplacianPMap = D† D`) on
   `L²(ℝ)` with `(-c : ℝ) ∈ continuousResolventSet` and `‖resolvent (-c)‖ ≤ c⁻¹`.
5. Quasilinear divergence operator `quasilinearDivMap u = (u² u')' = 2 u (u')² + u² u''`, proved
   `ContDiff ℝ ⊤`, with exact first/second Fréchet derivatives and divergence-form identities.
6. Explicit nontrivial Gaussian witness `realLineGaussianH2` (`x ↦ exp (-x²)`).

## Main declarations

* `TauCeti.h1ValueL`, `TauCeti.h1DerivL`, `TauCeti.h2ToH1L`, `TauCeti.h2ValueL`,
  `TauCeti.h2DerivL`, `TauCeti.h2SecondDerivL`, `TauCeti.h2DerivToH1L`, `TauCeti.h2MkOfH1Deriv`
* `TauCeti.h1ToLInftyL`, `TauCeti.h2ToLInftyL`, `TauCeti.h2DerivToLInftyL`
* `TauCeti.lpInftyMulL2`, `TauCeti.lpInftyMulInfty`
* `TauCeti.integral_deriv_mul_h1ValueL`, `TauCeti.inner_h1DerivL_eq_neg_inner`,
  `TauCeti.inner_h2SecondDerivL_eq_neg_inner`, `TauCeti.inner_h2SecondDerivL_self`,
  `TauCeti.h2OfContDiff`
* `TauCeti.realLineNegLaplacianPMap`, `TauCeti.isSelfAdjoint_realLineNegLaplacianPMap`,
  `TauCeti.isClosed_realLineNegLaplacianPMap`, `TauCeti.isFormalAdjoint_realLineNegLaplacianPMap`,
  `TauCeti.inner_realLineNegLaplacianPMap_nonneg`,
  `TauCeti.neg_mem_resolventSet_realLineNegLaplacianPMap`,
  `TauCeti.norm_resolvent_realLineNegLaplacianPMap_le`,
  `TauCeti.bijective_realLineNegLaplacian_add_smul`
* `TauCeti.quasilinearDivMap`, `TauCeti.contDiff_quasilinearDivMap`,
  `TauCeti.quasilinearDivMap_zero`, `TauCeti.fderiv_quasilinearDivMap_zero`,
  `TauCeti.fderiv_quasilinearDivMap_apply`, `TauCeti.fderiv_fderiv_quasilinearDivMap_apply`,
  `TauCeti.integral_quasilinearDivMap_testFunction`,
  `TauCeti.integral_fderiv_quasilinearDivMap_testFunction`,
  `TauCeti.integral_fderiv_fderiv_quasilinearDivMap_testFunction`
* `TauCeti.realLineGaussianH2`, `TauCeti.realLineGaussianH2_ne_zero`,
  `TauCeti.norm_realLineGaussianH2_pos`, `TauCeti.quasilinearDivMap_realLineGaussianH2_ne_zero`
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace LinearPMap NNReal Topology

namespace TauCeti

/-! ### Auxiliary lemmas -/

private lemma restrict_top_volume_eq :
    (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = (volume : Measure ℝ) := by
  rw [Opens.coe_top, Measure.restrict_univ]

private lemma finrank_real_lt_two : (Module.finrank ℝ ℝ : ℝ≥0) < (2 : ℝ≥0) := by simp

local instance instFactOneLeTwoRealLineH2 : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

private abbrev castTopL2 :
    Lp ℝ 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) →L[ℝ]
      Lp ℝ 2 (volume : Measure ℝ) :=
  (castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2)
    restrict_top_volume_eq).toLinearIsometry.toContinuousLinearMap

private lemma innerSL_apply_eq_of_real (L : ℝ →L[ℝ] ℝ) : innerSL ℝ (L 1) = L := by
  ext; simp

private lemma norm_apply_one_eq (L : ℝ →L[ℝ] ℝ) : ‖L 1‖ = ‖L‖ := by
  refine le_antisymm (by simpa only [norm_one, mul_one] using L.le_opNorm 1)
    (opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_)
  have hx : L x = x • L 1 := by simpa only [smul_eq_mul, mul_one] using L.map_smul x (1 : ℝ)
  rw [hx, smul_eq_mul, norm_mul, mul_comm]

/-! ### Canonical `H¹(ℝ)` and `H²(ℝ)` operators & `L^∞` Sobolev embeddings -/

/-- Canonical value projection `H¹(ℝ) →L[ℝ] L²(ℝ)`. -/
def h1ValueL : W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  castTopL2.comp W1p.value

theorem h1ValueL_def :
    h1ValueL = ((castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2)
      (by rw [Opens.coe_top, Measure.restrict_univ] :
        (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = (volume : Measure ℝ))
      ).toLinearIsometry.toContinuousLinearMap).comp W1p.value := (rfl)

/-- Canonical weak-derivative map `u ↦ u'` from `H¹(ℝ)` to `L²(ℝ)`. -/
def h1DerivL : W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  castTopL2.comp W1p.gradient

theorem h1DerivL_def :
    h1DerivL = ((castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2)
      (by rw [Opens.coe_top, Measure.restrict_univ] :
        (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = (volume : Measure ℝ))
      ).toLinearIsometry.toContinuousLinearMap).comp W1p.gradient := (rfl)

@[grind =] theorem coeFn_h1ValueL (u : W1p (volume : Measure ℝ) ⊤ 2) (x : ℝ) :
    h1ValueL u x = W1p.value u x := by
  rw [h1ValueL_def, comp_apply]
  exact coeFn_castLpₗᵢ restrict_top_volume_eq (W1p.value u) x

@[grind =] theorem coeFn_h1DerivL (u : W1p (volume : Measure ℝ) ⊤ 2) (x : ℝ) :
    h1DerivL u x = W1p.gradient u x := by
  rw [h1DerivL_def, comp_apply]
  exact coeFn_castLpₗᵢ restrict_top_volume_eq (W1p.gradient u) x

@[grind =] theorem norm_h1ValueL (u : W1p (volume : Measure ℝ) ⊤ 2) :
    ‖h1ValueL u‖ = ‖W1p.value u‖ := by
  rw [h1ValueL_def, comp_apply]
  exact (castLpₗᵢ (𝕜 := ℝ) restrict_top_volume_eq).norm_map _

@[grind =] theorem norm_h1DerivL (u : W1p (volume : Measure ℝ) ⊤ 2) :
    ‖h1DerivL u‖ = ‖W1p.gradient u‖ := by
  rw [h1DerivL_def, comp_apply]
  exact (castLpₗᵢ (𝕜 := ℝ) restrict_top_volume_eq).norm_map _

/-- Norm bound `‖h1ValueL u‖ ≤ ‖u‖`. -/
theorem norm_h1ValueL_le (u : W1p (volume : Measure ℝ) ⊤ 2) : ‖h1ValueL u‖ ≤ ‖u‖ := by
  rw [norm_h1ValueL]; exact W1p.norm_value_le u

/-- Norm bound `‖h1DerivL u‖ ≤ ‖u‖`. -/
theorem norm_h1DerivL_le (u : W1p (volume : Measure ℝ) ⊤ 2) : ‖h1DerivL u‖ ≤ ‖u‖ := by
  rw [norm_h1DerivL]; exact W1p.norm_gradient_le u

/-- Pythagorean decomposition of the squared `H¹(ℝ)` norm: `‖u‖² = ‖u‖_{L²}² + ‖u'‖_{L²}²`. -/
theorem norm_sq_h1_eq (u : W1p (volume : Measure ℝ) ⊤ 2) :
    ‖u‖ ^ 2 = ‖h1ValueL u‖ ^ 2 + ‖h1DerivL u‖ ^ 2 := by
  rw [norm_h1ValueL, norm_h1DerivL]; exact W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u

/-- The `L²(ℝ)` value determines an element of `H¹(ℝ)` uniquely. -/
theorem h1ValueL_injective : Function.Injective h1ValueL := fun u v h ↦ by
  apply W1p.ext_value
  rw [h1ValueL_def, comp_apply, comp_apply] at h
  exact (castLpₗᵢ (𝕜 := ℝ) restrict_top_volume_eq).injective h

/-- The weak derivative `h1DerivL u` satisfies `HasWeakLineDerivOn` in direction `1`. -/
theorem hasWeakLineDerivOn_h1ValueL (u : W1p (volume : Measure ℝ) ⊤ 2) :
    HasWeakLineDerivOn (volume : Measure ℝ) ⊤ (h1ValueL u) (h1DerivL u) 1 := by
  refine ((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn 1 |>.congr_ae ?_).congr_ae_deriv ?_
  · exact Eventually.of_forall fun x ↦ (coeFn_h1ValueL u x).symm
  · exact Eventually.of_forall fun x ↦ by
      simp only [innerSL_apply_apply, RCLike.inner_apply, conj_trivial, one_mul, coeFn_h1DerivL]

/-- Canonical forgetful projection `H²(ℝ) →L[ℝ] H¹(ℝ)`. -/
def h2ToH1L : Wkp (volume : Measure ℝ) ⊤ 2 2 →L[ℝ] W1p (volume : Measure ℝ) ⊤ 2 :=
  Wkp.firstOrderL 1

theorem h2ToH1L_def : h2ToH1L = Wkp.firstOrderL 1 := (rfl)

@[grind =] theorem h2ToH1L_eq_lowerOrder (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    h2ToH1L u = Wkp.lowerOrder 1 u := by
  rw [h2ToH1L_def, Wkp.firstOrderL_apply, Wkp.firstOrder_one]

/-- The forgetful inclusion `H²(ℝ) → H¹(ℝ)` is injective. -/
theorem h2ToH1L_injective : Function.Injective h2ToH1L := fun u v h ↦
  Wkp.ext_lowerOrder 1 <| by
    have h' : (Wkp.lowerOrder 1 u : W1p (volume : Measure ℝ) ⊤ 2) = Wkp.lowerOrder 1 v := by
      rw [← h2ToH1L_eq_lowerOrder u, ← h2ToH1L_eq_lowerOrder v, h]
    exact h'

/-- Norm bound `‖h2ToH1L u‖ ≤ ‖u‖`. -/
theorem norm_h2ToH1L_le (u : Wkp (volume : Measure ℝ) ⊤ 2 2) : ‖h2ToH1L u‖ ≤ ‖u‖ := by
  rw [h2ToH1L_eq_lowerOrder]; exact Wkp.norm_lowerOrder_le 1 u

/-- Canonical value projection `H²(ℝ) →L[ℝ] L²(ℝ)`. -/
def h2ValueL : Wkp (volume : Measure ℝ) ⊤ 2 2 →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  h1ValueL.comp h2ToH1L

theorem h2ValueL_def : h2ValueL = h1ValueL.comp h2ToH1L := (rfl)

@[grind =] theorem h2ValueL_apply (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    h2ValueL u = h1ValueL (h2ToH1L u) := (rfl)

@[grind =] theorem coeFn_h2ValueL (u : Wkp (volume : Measure ℝ) ⊤ 2 2) (x : ℝ) :
    h2ValueL u x = Wkp.value 2 u x := by
  rw [h2ValueL_apply, coeFn_h1ValueL, h2ToH1L_eq_lowerOrder, Wkp.value_lowerOrder_one]

/-- The `L²(ℝ)` value determines an element of `H²(ℝ)` uniquely. -/
theorem h2ValueL_injective : Function.Injective h2ValueL :=
  h1ValueL_injective.comp h2ToH1L_injective

/-- Norm bound `‖h2ValueL u‖ ≤ ‖u‖`. -/
theorem norm_h2ValueL_le (u : Wkp (volume : Measure ℝ) ⊤ 2 2) : ‖h2ValueL u‖ ≤ ‖u‖ :=
  (norm_h1ValueL_le _).trans (norm_h2ToH1L_le u)

/-- Canonical first weak-derivative map `u ↦ u'` from `H²(ℝ)` to `L²(ℝ)`. -/
def h2DerivL : Wkp (volume : Measure ℝ) ⊤ 2 2 →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  h1DerivL.comp h2ToH1L

theorem h2DerivL_def : h2DerivL = h1DerivL.comp h2ToH1L := (rfl)

@[grind =] theorem h2DerivL_apply (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    h2DerivL u = h1DerivL (h2ToH1L u) := (rfl)

/-- Norm bound `‖h2DerivL u‖ ≤ ‖u‖`. -/
theorem norm_h2DerivL_le (u : Wkp (volume : Measure ℝ) ⊤ 2 2) : ‖h2DerivL u‖ ≤ ‖u‖ :=
  (norm_h1DerivL_le _).trans (norm_h2ToH1L_le u)

/-- Canonical second weak-derivative map `u ↦ u''` from `H²(ℝ)` to `L²(ℝ)`, evaluating
`IteratedGradient ℝ 1 = ℝ →L[ℝ] ℝ` at `1`. -/
def h2SecondDerivL : Wkp (volume : Measure ℝ) ⊤ 2 2 →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  castTopL2.comp (((apply ℝ ℝ (1 : ℝ)).compLpL 2
    ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ))).comp (Wkp.iteratedGradientL 1))

theorem h2SecondDerivL_def :
    h2SecondDerivL = ((castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2)
      (by rw [Opens.coe_top, Measure.restrict_univ] :
        (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = (volume : Measure ℝ))
      ).toLinearIsometry.toContinuousLinearMap).comp
      (((apply ℝ ℝ (1 : ℝ)).compLpL 2
        ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ))).comp
        (Wkp.iteratedGradientL 1)) := (rfl)

/-- Almost everywhere on `ℝ`, `h2SecondDerivL u` equals `Wkp.iteratedGradient 1 u x 1`. -/
theorem h2SecondDerivL_ae (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    (h2SecondDerivL u : ℝ → ℝ) =ᵐ[volume] fun x ↦ Wkp.iteratedGradient 1 u x 1 := by
  have hcoe := ((apply ℝ ℝ (1 : ℝ)).coeFn_compLpL (Wkp.iteratedGradient 1 u)).filter_mono
    (ae_mono restrict_top_volume_eq.ge)
  filter_upwards [hcoe] with x hx
  rw [h2SecondDerivL_def, comp_apply, comp_apply, Wkp.iteratedGradientL_apply]
  exact (coeFn_castLpₗᵢ restrict_top_volume_eq _ x).trans hx

@[grind =] theorem norm_h2SecondDerivL (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    ‖h2SecondDerivL u‖ = ‖Wkp.iteratedGradient 1 u‖ := by
  have hcast : ‖h2SecondDerivL u‖ = ‖((apply ℝ ℝ (1 : ℝ)).compLpL 2
      ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ))) (Wkp.iteratedGradient 1 u)‖ := by
    rw [h2SecondDerivL_def, comp_apply, comp_apply, Wkp.iteratedGradientL_apply]
    exact (castLpₗᵢ (𝕜 := ℝ) restrict_top_volume_eq).norm_map _
  rw [hcast, Lp.norm_def, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [(apply ℝ ℝ (1 : ℝ)).coeFn_compLpL (Wkp.iteratedGradient 1 u)] with x hx
  rw [hx, apply_apply, norm_apply_one_eq]

/-- Norm bound `‖h2SecondDerivL u‖ ≤ ‖u‖`. -/
theorem norm_h2SecondDerivL_le (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    ‖h2SecondDerivL u‖ ≤ ‖u‖ := by
  rw [norm_h2SecondDerivL]; exact Wkp.norm_iteratedGradient_le 1 u

/-- Exact Pythagorean decomposition `‖u‖² = ‖u‖_{L²}² + ‖u'‖_{L²}² + ‖u''‖_{L²}²`. -/
theorem norm_sq_h2_eq (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    ‖u‖ ^ 2 = ‖h2ValueL u‖ ^ 2 + ‖h2DerivL u‖ ^ 2 + ‖h2SecondDerivL u‖ ^ 2 := by
  rw [Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1 u,
    Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 0 (Wkp.lowerOrder 1 u),
    Wkp.lowerOrder_zero, Wkp.iteratedGradient_zero, ← norm_h2SecondDerivL,
    h2ValueL_apply, norm_h1ValueL, h2DerivL_apply, norm_h1DerivL, h2ToH1L_eq_lowerOrder]

private def h2DerivToH1Fun (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    W1p (volume : Measure ℝ) ⊤ 2 :=
  let g := ((apply ℝ ℝ (1 : ℝ)).compLpL 2
    ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ))) (Wkp.iteratedGradient 1 u)
  W1p.mk (W1p.gradient (h2ToH1L u)) g <| by
    have hw := Wkp.hasWeakFDerivOn_iteratedGradient 0 u
    rw [Wkp.iteratedGradient_zero, ← h2ToH1L_eq_lowerOrder u] at hw
    refine hw.congr_ae_deriv ?_
    filter_upwards [(apply ℝ ℝ (1 : ℝ)).coeFn_compLpL (Wkp.iteratedGradient 1 u)] with x hx
    rw [hx, apply_apply]; exact (innerSL_apply_eq_of_real _).symm

private def h2DerivToH1LinearMap :
    Wkp (volume : Measure ℝ) ⊤ 2 2 →ₗ[ℝ] W1p (volume : Measure ℝ) ⊤ 2 where
  toFun := h2DerivToH1Fun
  map_add' u v := W1p.ext_value <| by
    have h1 : W1p.value (h2DerivToH1Fun (u + v)) = W1p.gradient (h2ToH1L (u + v)) :=
      W1p.value_mk _ _ _
    have h2 : W1p.value (h2DerivToH1Fun u + h2DerivToH1Fun v) =
        W1p.gradient (h2ToH1L u) + W1p.gradient (h2ToH1L v) := by
      rw [map_add]
      exact congrArg₂ (· + ·) (W1p.value_mk _ _ _) (W1p.value_mk _ _ _)
    rw [h1, h2, map_add, map_add]
  map_smul' c u := W1p.ext_value <| by
    have h1 : W1p.value (h2DerivToH1Fun (c • u)) = W1p.gradient (h2ToH1L (c • u)) :=
      W1p.value_mk _ _ _
    have h2 : W1p.value (c • h2DerivToH1Fun u) = c • W1p.gradient (h2ToH1L u) := by
      rw [map_smul]
      exact congrArg (c • ·) (W1p.value_mk _ _ _)
    rw [RingHom.id_apply, h1, h2, map_smul, map_smul]

private theorem norm_h2DerivToH1Fun_le (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    ‖h2DerivToH1Fun u‖ ≤ ‖u‖ := by
  have hval : ‖W1p.value (h2DerivToH1Fun u)‖ = ‖h2DerivL u‖ := by
    rw [show W1p.value (h2DerivToH1Fun u) = W1p.gradient (h2ToH1L u) from W1p.value_mk _ _ _,
      h2DerivL_apply, norm_h1DerivL]
  have hgrad : ‖W1p.gradient (h2DerivToH1Fun u)‖ = ‖h2SecondDerivL u‖ := by
    rw [show W1p.gradient (h2DerivToH1Fun u) = ((apply ℝ ℝ (1 : ℝ)).compLpL 2
        ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ))) (Wkp.iteratedGradient 1 u)
        from W1p.gradient_mk _ _ _]
    symm
    rw [h2SecondDerivL_def, comp_apply, comp_apply, Wkp.iteratedGradientL_apply]
    exact (castLpₗᵢ (𝕜 := ℝ) restrict_top_volume_eq).norm_map _
  have hsq : ‖h2DerivToH1Fun u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, hval, hgrad, norm_sq_h2_eq]
    nlinarith [sq_nonneg ‖h2ValueL u‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Canonical differentiation map `u ↦ (u', u'')` sending `H²(ℝ)` continuously into `H¹(ℝ)`. -/
def h2DerivToH1L : Wkp (volume : Measure ℝ) ⊤ 2 2 →L[ℝ] W1p (volume : Measure ℝ) ⊤ 2 :=
  h2DerivToH1LinearMap.mkContinuous 1 fun u ↦ by
    rw [one_mul]; exact norm_h2DerivToH1Fun_le u

@[grind =] theorem h1ValueL_h2DerivToH1L (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    h1ValueL (h2DerivToH1L u) = h2DerivL u := by
  rw [h1ValueL_def, h2DerivL_def, comp_apply, comp_apply, h1DerivL_def, comp_apply]
  exact congrArg castTopL2 (W1p.value_mk _ _ _)

@[grind =] theorem h1DerivL_h2DerivToH1L (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    h1DerivL (h2DerivToH1L u) = h2SecondDerivL u := by
  rw [h1DerivL_def, h2SecondDerivL_def, comp_apply, comp_apply, comp_apply,
    Wkp.iteratedGradientL_apply]
  exact congrArg castTopL2 (W1p.gradient_mk _ _ _)

/-- Contraction bound `‖h2DerivToH1L u‖ ≤ ‖u‖`. -/
theorem norm_h2DerivToH1L_le (u : Wkp (volume : Measure ℝ) ⊤ 2 2) : ‖h2DerivToH1L u‖ ≤ ‖u‖ :=
  (h2DerivToH1L.le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg u)
    (LinearMap.mkContinuous_norm_le _ zero_le_one _))

/-- Assemble an `H²(ℝ)` element from `u, v ∈ H¹(ℝ)` satisfying `v = u'` in `L²(ℝ)`. -/
def h2MkOfH1Deriv (u v : W1p (volume : Measure ℝ) ⊤ 2) (h : h1ValueL v = h1DerivL u) :
    Wkp (volume : Measure ℝ) ⊤ 2 2 :=
  let u' : Wkp (volume : Measure ℝ) ⊤ 2 1 := u
  let lift : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) := smulRightL ℝ ℝ ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)
  let D : Lp (IteratedGradient ℝ 1) 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) :=
    lift.compLpL 2 _ (W1p.gradient v)
  Wkp.mk 0 u' D <| by
    have hv : W1p.value v = W1p.gradient u := by
      rw [h1ValueL_def, h1DerivL_def, comp_apply, comp_apply] at h
      exact (castLpₗᵢ (𝕜 := ℝ) restrict_top_volume_eq).injective h
    rw [Wkp.iteratedGradient_zero u', show (u' : W1p (volume : Measure ℝ) ⊤ 2) = u from rfl, ← hv]
    refine (W1p.hasWeakFDerivOn v).congr_ae_deriv ?_
    filter_upwards [lift.coeFn_compLpL (W1p.gradient v)] with x hx
    rw [hx]; ext; simp [lift]

@[grind =] theorem h2ToH1L_h2MkOfH1Deriv (u v : W1p (volume : Measure ℝ) ⊤ 2)
    (h : h1ValueL v = h1DerivL u) : h2ToH1L (h2MkOfH1Deriv u v h) = u := by
  rw [h2ToH1L_eq_lowerOrder]
  exact Wkp.lowerOrder_mk 0 (u : Wkp (volume : Measure ℝ) ⊤ 2 1) _ _

@[grind =] theorem h2ValueL_h2MkOfH1Deriv (u v : W1p (volume : Measure ℝ) ⊤ 2)
    (h : h1ValueL v = h1DerivL u) : h2ValueL (h2MkOfH1Deriv u v h) = h1ValueL u := by
  rw [h2ValueL_apply, h2ToH1L_h2MkOfH1Deriv]

@[grind =] theorem h2DerivL_h2MkOfH1Deriv (u v : W1p (volume : Measure ℝ) ⊤ 2)
    (h : h1ValueL v = h1DerivL u) : h2DerivL (h2MkOfH1Deriv u v h) = h1DerivL u := by
  rw [h2DerivL_apply, h2ToH1L_h2MkOfH1Deriv]

@[grind =] theorem h2SecondDerivL_h2MkOfH1Deriv (u v : W1p (volume : Measure ℝ) ⊤ 2)
    (h : h1ValueL v = h1DerivL u) : h2SecondDerivL (h2MkOfH1Deriv u v h) = h1DerivL v := by
  apply Lp.ext
  have h1 := h2SecondDerivL_ae (h2MkOfH1Deriv u v h)
  have hmk : Wkp.iteratedGradient 1 (h2MkOfH1Deriv u v h) =
      (smulRightL ℝ ℝ ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).compLpL 2 _ (W1p.gradient v) :=
    Wkp.iteratedGradient_mk 0 (u : Wkp (volume : Measure ℝ) ⊤ 2 1) _ _
  have hlift := ((smulRightL ℝ ℝ ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).coeFn_compLpL
    (W1p.gradient v)).filter_mono (ae_mono restrict_top_volume_eq.ge)
  filter_upwards [h1, hlift] with x hx hl
  rw [hx, hmk, hl, coeFn_h1DerivL, smulRightL_apply_apply, ContinuousLinearMap.smulRight_apply]
  exact one_smul ℝ _

/-- Continuous Sobolev embedding `H¹(ℝ) →L[ℝ] L^∞(ℝ)` via Morrey's embedding (`dim ℝ = 1 < 2`). -/
def h1ToLInftyL : W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] Lp ℝ ⊤ (volume : Measure ℝ) :=
  (BoundedContinuousFunction.toLpTop (volume : Measure ℝ) ℝ).comp
    (HolderSpace.toBoundedContinuousFunctionCLM.comp
      (W1p.morreyEmbedding (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0)) finrank_real_lt_two))

theorem h1ToLInftyL_def :
    h1ToLInftyL = (BoundedContinuousFunction.toLpTop (volume : Measure ℝ) ℝ).comp
      (HolderSpace.toBoundedContinuousFunctionCLM.comp
        (W1p.morreyEmbedding (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0))
          (by simp : (Module.finrank ℝ ℝ : ℝ≥0) < (2 : ℝ≥0)))) := (rfl)

/-- The `L^∞(ℝ)` embedding agrees almost everywhere with `h1ValueL u`. -/
theorem h1ToLInftyL_ae_eq (u : W1p (volume : Measure ℝ) ⊤ 2) :
    (h1ToLInftyL u : ℝ → ℝ) =ᵐ[volume] h1ValueL u := by
  let u' : W1p (volume : Measure ℝ) ⊤ ((2 : ℝ≥0) : ℝ≥0∞) := u
  have hval : h1ToLInftyL u = BoundedContinuousFunction.toLpTop (volume : Measure ℝ) ℝ
      (HolderSpace.toBoundedContinuousFunctionCLM
        (W1p.morreyEmbedding (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0))
          finrank_real_lt_two u')) := rfl
  have h1 := BoundedContinuousFunction.coeFn_toLpTop (volume : Measure ℝ) (𝕜 := ℝ)
    (HolderSpace.toBoundedContinuousFunctionCLM
      (W1p.morreyEmbedding (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0)) finrank_real_lt_two u'))
  have h2 := W1p.value_ae_eq_morreyEmbedding (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0))
    finrank_real_lt_two u'
  filter_upwards [h1, h2] with x hx1 hx2
  rw [hval, hx1, HolderSpace.toBoundedContinuousFunctionCLM_apply,
    HolderSpace.toBoundedContinuousFunction_apply, coeFn_h1ValueL]
  exact hx2.symm

/-- The `L^∞(ℝ)` embedding of `H¹(ℝ)` is injective. -/
theorem h1ToLInftyL_injective : Function.Injective h1ToLInftyL := fun u v h ↦
  h1ValueL_injective <| Lp.ext <| (h1ToLInftyL_ae_eq u).symm.trans (h ▸ h1ToLInftyL_ae_eq v)

/-- Continuous Sobolev embedding `H²(ℝ) →L[ℝ] L^∞(ℝ)`. -/
def h2ToLInftyL : Wkp (volume : Measure ℝ) ⊤ 2 2 →L[ℝ] Lp ℝ ⊤ (volume : Measure ℝ) :=
  h1ToLInftyL.comp h2ToH1L

theorem h2ToLInftyL_def : h2ToLInftyL = h1ToLInftyL.comp h2ToH1L := (rfl)

@[grind =] theorem h2ToLInftyL_apply (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    h2ToLInftyL u = h1ToLInftyL (h2ToH1L u) := (rfl)

/-- The `L^∞(ℝ)` embedding of `H²(ℝ)` agrees almost everywhere with `h2ValueL u`. -/
theorem h2ToLInftyL_ae_eq (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    (h2ToLInftyL u : ℝ → ℝ) =ᵐ[volume] h2ValueL u := h1ToLInftyL_ae_eq (h2ToH1L u)

/-- Continuous Sobolev embedding `u ↦ u'` from `H²(ℝ)` into `L^∞(ℝ)`. -/
def h2DerivToLInftyL : Wkp (volume : Measure ℝ) ⊤ 2 2 →L[ℝ] Lp ℝ ⊤ (volume : Measure ℝ) :=
  h1ToLInftyL.comp h2DerivToH1L

theorem h2DerivToLInftyL_def : h2DerivToLInftyL = h1ToLInftyL.comp h2DerivToH1L := (rfl)

@[grind =] theorem h2DerivToLInftyL_apply (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    h2DerivToLInftyL u = h1ToLInftyL (h2DerivToH1L u) := (rfl)

/-- The `L^∞(ℝ)` derivative embedding agrees almost everywhere with `h2DerivL u`. -/
theorem h2DerivToLInftyL_ae_eq (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    (h2DerivToLInftyL u : ℝ → ℝ) =ᵐ[volume] h2DerivL u := by
  rw [h2DerivToLInftyL_apply, ← h1ValueL_h2DerivToH1L u]; exact h1ToLInftyL_ae_eq (h2DerivToH1L u)

/-! ### Bilinear `L^∞ × L² → L²` and `L^∞ × L^∞ → L^∞` multiplication CLMs -/

private theorem norm_mul_real_le_one : ‖mul ℝ ℝ‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul]; exact opNorm_le_bound _ (norm_nonneg x) fun y ↦ by simp

/-- Continuous bilinear pointwise multiplication `L^∞(ℝ) × L²(ℝ) → L²(ℝ)` of norm at most `1`. -/
def lpInftyMulL2 :
    Lp ℝ ⊤ (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) →L[ℝ]
      Lp ℝ 2 (volume : Measure ℝ) :=
  (mul ℝ ℝ).holderL (volume : Measure ℝ) ⊤ 2 2

theorem lpInftyMulL2_def :
    lpInftyMulL2 = (mul ℝ ℝ).holderL (volume : Measure ℝ) ⊤ 2 2 := (rfl)

/-- Pointwise almost-everywhere product formula for `lpInftyMulL2`. -/
theorem lpInftyMulL2_ae (f : Lp ℝ ⊤ (volume : Measure ℝ)) (g : Lp ℝ 2 (volume : Measure ℝ)) :
    (lpInftyMulL2 f g : ℝ → ℝ) =ᵐ[volume] fun x ↦ f x * g x :=
  (mul ℝ ℝ).coeFn_holder (r := 2) f g

/-- Operator norm bound `‖lpInftyMulL2‖ ≤ 1`. -/
theorem opNorm_lpInftyMulL2_le : ‖lpInftyMulL2‖ ≤ 1 :=
  ((mul ℝ ℝ).norm_holderL_le (μ := (volume : Measure ℝ)) (p := ⊤) (q := 2) (r := 2)).trans
    norm_mul_real_le_one

/-- Bilinear norm bound `‖lpInftyMulL2 f g‖ ≤ ‖f‖ * ‖g‖`. -/
theorem norm_lpInftyMulL2_le (f : Lp ℝ ⊤ (volume : Measure ℝ)) (g : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖lpInftyMulL2 f g‖ ≤ ‖f‖ * ‖g‖ :=
  (lpInftyMulL2.le_opNorm₂ f g).trans <| by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right opNorm_lpInftyMulL2_le (norm_nonneg f)) (norm_nonneg g)

/-- Continuous bilinear pointwise multiplication `L^∞(ℝ) × L^∞(ℝ) → L^∞(ℝ)` of norm at most `1`. -/
def lpInftyMulInfty :
    Lp ℝ ⊤ (volume : Measure ℝ) →L[ℝ] Lp ℝ ⊤ (volume : Measure ℝ) →L[ℝ]
      Lp ℝ ⊤ (volume : Measure ℝ) :=
  (mul ℝ ℝ).holderL (volume : Measure ℝ) ⊤ ⊤ ⊤

theorem lpInftyMulInfty_def :
    lpInftyMulInfty = (mul ℝ ℝ).holderL (volume : Measure ℝ) ⊤ ⊤ ⊤ := (rfl)

/-- Pointwise almost-everywhere product formula for `lpInftyMulInfty`. -/
theorem lpInftyMulInfty_ae (f g : Lp ℝ ⊤ (volume : Measure ℝ)) :
    (lpInftyMulInfty f g : ℝ → ℝ) =ᵐ[volume] fun x ↦ f x * g x :=
  (mul ℝ ℝ).coeFn_holder (r := ⊤) f g

/-- Operator norm bound `‖lpInftyMulInfty‖ ≤ 1`. -/
theorem opNorm_lpInftyMulInfty_le : ‖lpInftyMulInfty‖ ≤ 1 :=
  ((mul ℝ ℝ).norm_holderL_le (μ := (volume : Measure ℝ)) (p := ⊤) (q := ⊤) (r := ⊤)).trans
    norm_mul_real_le_one

/-- Bilinear norm bound `‖lpInftyMulInfty f g‖ ≤ ‖f‖ * ‖g‖`. -/
theorem norm_lpInftyMulInfty_le (f g : Lp ℝ ⊤ (volume : Measure ℝ)) :
    ‖lpInftyMulInfty f g‖ ≤ ‖f‖ * ‖g‖ :=
  (lpInftyMulInfty.le_opNorm₂ f g).trans <| by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right opNorm_lpInftyMulInfty_le (norm_nonneg f)) (norm_nonneg g)

/-- Commutativity of `lpInftyMulInfty`. -/
theorem lpInftyMulInfty_comm (f g : Lp ℝ ⊤ (volume : Measure ℝ)) :
    lpInftyMulInfty f g = lpInftyMulInfty g f :=
  Lp.ext <| by
    filter_upwards [lpInftyMulInfty_ae f g, lpInftyMulInfty_ae g f] with x h1 h2
    rw [h1, h2, mul_comm]

/-- Associativity of the `L^∞(ℝ)` module action on `L²(ℝ)`. -/
theorem lpInftyMulL2_assoc (f g : Lp ℝ ⊤ (volume : Measure ℝ)) (h : Lp ℝ 2 (volume : Measure ℝ)) :
    lpInftyMulL2 (lpInftyMulInfty f g) h = lpInftyMulL2 f (lpInftyMulL2 g h) :=
  Lp.ext <| by
    filter_upwards [lpInftyMulL2_ae (lpInftyMulInfty f g) h, lpInftyMulInfty_ae f g,
      lpInftyMulL2_ae f (lpInftyMulL2 g h), lpInftyMulL2_ae g h] with x h1 h2 h3 h4
    rw [h1, h2, h3, h4, mul_assoc]

/-! ### Whole-line integration by parts & smooth `H²` constructor -/

private theorem h1ValueL_ofTestFunction_ae (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (h1ValueL (W1p.ofTestFunctionₗ volume ⊤ 2 φ) : ℝ → ℝ) =ᵐ[volume] (φ : ℝ → ℝ) :=
  (W1p.value_ofTestFunctionₗ_top_ae (mu := (volume : Measure ℝ)) (p := 2) φ).mono fun x hx ↦ by
    rw [coeFn_h1ValueL, hx]

private theorem h1DerivL_ofTestFunction_ae (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (h1DerivL (W1p.ofTestFunctionₗ volume ⊤ 2 φ) : ℝ → ℝ) =ᵐ[volume] deriv (φ : ℝ → ℝ) :=
  (W1p.gradient_ofTestFunctionₗ_top_ae (mu := (volume : Measure ℝ)) (p := 2) φ).mono fun x hx ↦ by
    rw [coeFn_h1DerivL, hx, gradient_eq_deriv']

/-- Test-function integration-by-parts identity: `∫ φ' u = -∫ φ u'` for `φ ∈ 𝓓(⊤, ℝ)`. -/
theorem integral_deriv_mul_h1ValueL (u : W1p (volume : Measure ℝ) ⊤ 2)
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ∫ x, deriv (φ : ℝ → ℝ) x * h1ValueL u x = -∫ x, (φ : ℝ → ℝ) x * h1DerivL u x := by
  have hw := (hasWeakLineDerivOn_iff_testFunction.mp (hasWeakLineDerivOn_h1ValueL u)).2.2.2 φ
  calc ∫ x, deriv (φ : ℝ → ℝ) x * h1ValueL u x
      = ∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 • h1ValueL u x :=
        integral_congr_ae (Eventually.of_forall fun x ↦ by
          dsimp only
          rw [(φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv, smul_eq_mul]; rfl)
    _ = -∫ x, (φ : ℝ → ℝ) x • h1DerivL u x := hw
    _ = -∫ x, (φ : ℝ → ℝ) x * h1DerivL u x := by simp only [smul_eq_mul]

/-- **Whole-line integration by parts in `H¹(ℝ)`**: `⟪u', v⟫_{L²} = -⟪u, v'⟫_{L²}`. -/
theorem inner_h1DerivL_eq_neg_inner (u v : W1p (volume : Measure ℝ) ⊤ 2) :
    inner ℝ (h1DerivL u) (h1ValueL v) = -inner ℝ (h1ValueL u) (h1DerivL v) := by
  have hlhs : Continuous (fun w ↦ inner ℝ (h1DerivL u) (h1ValueL w)) :=
    (innerSL ℝ (h1DerivL u)).continuous.comp h1ValueL.continuous
  have hrhs : Continuous (fun w ↦ -inner ℝ (h1ValueL u) (h1DerivL w)) :=
    ((innerSL ℝ (h1ValueL u)).continuous.comp h1DerivL.continuous).neg
  have hd := W1p.denseRange_ofTestFunctionₗ_top (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0∞))
    ENNReal.ofNat_ne_top
  refine congrFun (hlhs.ext_on hd hrhs ?_) v
  rintro _ ⟨φ, rfl⟩
  dsimp only; rw [L2.inner_def, L2.inner_def]
  have h1 : ∫ x, inner ℝ (h1DerivL u x) (h1ValueL (W1p.ofTestFunctionₗ volume ⊤ 2 φ) x) =
      ∫ x, (φ : ℝ → ℝ) x * h1DerivL u x :=
    integral_congr_ae ((h1ValueL_ofTestFunction_ae φ).mono fun x hx ↦ by
      simp only [RCLike.inner_apply, conj_trivial, hx])
  have h2 : ∫ x, inner ℝ (h1ValueL u x) (h1DerivL (W1p.ofTestFunctionₗ volume ⊤ 2 φ) x) =
      ∫ x, deriv (φ : ℝ → ℝ) x * h1ValueL u x :=
    integral_congr_ae ((h1DerivL_ofTestFunction_ae φ).mono fun x hx ↦ by
      simp only [RCLike.inner_apply, conj_trivial, hx])
  rw [h1, h2, integral_deriv_mul_h1ValueL u φ, neg_neg]

/-- **Whole-line integration by parts for `H²(ℝ)` against `H¹(ℝ)`**: `⟪u'', v⟫ = -⟪u', v'⟫`. -/
theorem inner_h2SecondDerivL_eq_neg_inner (u : Wkp (volume : Measure ℝ) ⊤ 2 2)
    (v : W1p (volume : Measure ℝ) ⊤ 2) :
    inner ℝ (h2SecondDerivL u) (h1ValueL v) = -inner ℝ (h2DerivL u) (h1DerivL v) := by
  have h := inner_h1DerivL_eq_neg_inner (h2DerivToH1L u) v
  rwa [h1DerivL_h2DerivToH1L, h1ValueL_h2DerivToH1L] at h

/-- **Self-pairing identity for `H²(ℝ)`**: `⟪u'', u⟫_{L²} = -‖u'‖_{L²}²`. -/
theorem inner_h2SecondDerivL_self (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    inner ℝ (h2SecondDerivL u) (h2ValueL u) = -‖h2DerivL u‖ ^ 2 := by
  rw [h2ValueL_apply, inner_h2SecondDerivL_eq_neg_inner u (h2ToH1L u), ← h2DerivL_apply,
    real_inner_self_eq_norm_sq]

private def h1OfContDiff1 {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hg0 : MemLp g 2 (volume : Measure ℝ)) (hg1 : MemLp (deriv g) 2 (volume : Measure ℝ)) :
    W1p (volume : Measure ℝ) ⊤ 2 :=
  have hg0' : MemLp g 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    rwa [restrict_top_volume_eq]
  have hg1' : MemLp (deriv g) 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    rwa [restrict_top_volume_eq]
  W1p.mk (hg0'.toLp g) (hg1'.toLp (deriv g)) <| by
    have hw := hasWeakFDerivOn_of_differentiableOn (μ := (volume : Measure ℝ)) (Ω := ⊤)
      ((hg.continuous_fderiv one_ne_zero).locallyIntegrable.locallyIntegrableOn _)
      (fun x _ ↦ hg.differentiable one_ne_zero x)
    refine (hw.congr_ae hg0'.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hg1'.coeFn_toLp] with x hx
    rw [hx]; exact (innerSL_apply_eq_of_real (fderiv ℝ g x)).symm

private theorem h1ValueL_h1OfContDiff1_ae {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hg0 : MemLp g 2 (volume : Measure ℝ)) (hg1 : MemLp (deriv g) 2 (volume : Measure ℝ)) :
    (h1ValueL (h1OfContDiff1 hg hg0 hg1) : ℝ → ℝ) =ᵐ[volume] g := by
  have hg0' : MemLp g 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    rwa [restrict_top_volume_eq]
  filter_upwards [hg0'.coeFn_toLp.filter_mono (ae_mono restrict_top_volume_eq.ge)] with x hx
  rw [coeFn_h1ValueL, h1OfContDiff1, W1p.value_mk]; exact hx

private theorem h1DerivL_h1OfContDiff1_ae {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hg0 : MemLp g 2 (volume : Measure ℝ)) (hg1 : MemLp (deriv g) 2 (volume : Measure ℝ)) :
    (h1DerivL (h1OfContDiff1 hg hg0 hg1) : ℝ → ℝ) =ᵐ[volume] deriv g := by
  have hg1' : MemLp (deriv g) 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    rwa [restrict_top_volume_eq]
  filter_upwards [hg1'.coeFn_toLp.filter_mono (ae_mono restrict_top_volume_eq.ge)] with x hx
  rw [coeFn_h1DerivL, h1OfContDiff1, W1p.gradient_mk]; exact hx

/-- **Smooth constructor for `H²(ℝ)`**: lifts any `C²` function `f : ℝ → ℝ` with `f, f', f'' ∈ L²`
explicitly into `Wkp (volume : Measure ℝ) ⊤ 2 2`. -/
def h2OfContDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hf0 : MemLp f 2 (volume : Measure ℝ))
    (hf1 : MemLp (deriv f) 2 (volume : Measure ℝ))
    (hf2 : MemLp (deriv (deriv f)) 2 (volume : Measure ℝ)) :
    Wkp (volume : Measure ℝ) ⊤ 2 2 :=
  h2MkOfH1Deriv (h1OfContDiff1 (hf.of_le (by norm_num)) hf0 hf1)
    (h1OfContDiff1 hf.deriv' hf1 hf2) <| Lp.ext <|
      (h1ValueL_h1OfContDiff1_ae hf.deriv' hf1 hf2).trans
        (h1DerivL_h1OfContDiff1_ae (hf.of_le (by norm_num)) hf0 hf1).symm

/-- Almost-everywhere value representative of `h2OfContDiff`. -/
theorem h2ValueL_h2OfContDiff_ae {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf0 : MemLp f 2 (volume : Measure ℝ)) (hf1 : MemLp (deriv f) 2 (volume : Measure ℝ))
    (hf2 : MemLp (deriv (deriv f)) 2 (volume : Measure ℝ)) :
    (h2ValueL (h2OfContDiff hf hf0 hf1 hf2) : ℝ → ℝ) =ᵐ[volume] f := by
  unfold h2OfContDiff; rw [h2ValueL_h2MkOfH1Deriv]; exact h1ValueL_h1OfContDiff1_ae _ hf0 hf1

/-- Almost-everywhere first weak-derivative representative of `h2OfContDiff`. -/
theorem h2DerivL_h2OfContDiff_ae {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf0 : MemLp f 2 (volume : Measure ℝ)) (hf1 : MemLp (deriv f) 2 (volume : Measure ℝ))
    (hf2 : MemLp (deriv (deriv f)) 2 (volume : Measure ℝ)) :
    (h2DerivL (h2OfContDiff hf hf0 hf1 hf2) : ℝ → ℝ) =ᵐ[volume] deriv f := by
  unfold h2OfContDiff; rw [h2DerivL_h2MkOfH1Deriv]; exact h1DerivL_h1OfContDiff1_ae _ hf0 hf1

/-- Almost-everywhere second weak-derivative representative of `h2OfContDiff`. -/
theorem h2SecondDerivL_h2OfContDiff_ae {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf0 : MemLp f 2 (volume : Measure ℝ)) (hf1 : MemLp (deriv f) 2 (volume : Measure ℝ))
    (hf2 : MemLp (deriv (deriv f)) 2 (volume : Measure ℝ)) :
    (h2SecondDerivL (h2OfContDiff hf hf0 hf1 hf2) : ℝ → ℝ) =ᵐ[volume] deriv (deriv f) := by
  unfold h2OfContDiff; rw [h2SecondDerivL_h2MkOfH1Deriv]; exact h1DerivL_h1OfContDiff1_ae _ hf1 hf2

/-! ### Closed self-adjoint 1D Laplacian `-d²/dx²` on `L²(ℝ)` -/

private def realLineDerivPMap :
    Lp ℝ 2 (volume : Measure ℝ) →ₗ.[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  (LinearMap.range ((h1ValueL.prod h1DerivL :
    W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] _) : W1p (volume : Measure ℝ) ⊤ 2 →ₗ[ℝ] _)).toLinearPMap

private theorem graph_realLineDerivPMap :
    realLineDerivPMap.graph = LinearMap.range ((h1ValueL.prod h1DerivL :
      W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] _) : W1p (volume : Measure ℝ) ⊤ 2 →ₗ[ℝ] _) := by
  refine Submodule.toLinearPMap_graph_eq _ fun ⟨x, y⟩ ⟨u, h⟩ hx0 ↦ ?_
  simp only [coe_coe, ContinuousLinearMap.prod_apply, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
  have hu : u = 0 := h1ValueL_injective (by rwa [map_zero])
  simp [hu]

private theorem mem_graph_realLineDerivPMap_iff
    {p : Lp ℝ 2 (volume : Measure ℝ) × Lp ℝ 2 (volume : Measure ℝ)} :
    p ∈ realLineDerivPMap.graph ↔
      ∃ u : W1p (volume : Measure ℝ) ⊤ 2, h1ValueL u = p.1 ∧ h1DerivL u = p.2 := by
  rw [graph_realLineDerivPMap, LinearMap.mem_range]
  simp only [coe_coe, ContinuousLinearMap.prod_apply, Prod.ext_iff]

private theorem mem_domain_realLineDerivPMap_iff {f : Lp ℝ 2 (volume : Measure ℝ)} :
    f ∈ realLineDerivPMap.domain ↔ ∃ u : W1p (volume : Measure ℝ) ⊤ 2, h1ValueL u = f := by
  rw [LinearPMap.mem_domain_iff]; simp only [mem_graph_realLineDerivPMap_iff]
  exact ⟨fun ⟨_, u, hu, _⟩ ↦ ⟨u, hu⟩, fun ⟨u, hu⟩ ↦ ⟨_, u, hu, rfl⟩⟩

private theorem realLineDerivPMap_apply {f : realLineDerivPMap.domain}
    {u : W1p (volume : Measure ℝ) ⊤ 2} (h : h1ValueL u = f) :
    realLineDerivPMap f = h1DerivL u := by
  obtain ⟨v, hv, hd⟩ := mem_graph_realLineDerivPMap_iff.mp (LinearPMap.mem_graph _ f)
  rw [← h1ValueL_injective (hv.trans h.symm)]; exact hd.symm

private theorem isClosed_realLineDerivPMap : realLineDerivPMap.IsClosed := by
  let T := h1ValueL.prod h1DerivL
  have hbound : ∀ u : W1p (volume : Measure ℝ) ⊤ 2, ‖u‖ ≤ (2 : ℝ≥0) * ‖T u‖ := fun u ↦ by
    have h1 : ‖h1ValueL u‖ ≤ ‖T u‖ := norm_fst_le (T u)
    have h2 : ‖h1DerivL u‖ ≤ ‖T u‖ := norm_snd_le (T u)
    have hle := W1p.norm_le_norm_value_add_norm_gradient u
    rw [← norm_h1ValueL, ← norm_h1DerivL] at hle; push_cast; linarith
  rw [LinearPMap.IsClosed, graph_realLineDerivPMap, LinearMap.coe_range]
  exact (T.antilipschitz_of_bound hbound).isClosed_range T.uniformContinuous

private theorem dense_domain_realLineDerivPMap :
    Dense (realLineDerivPMap.domain : Set (Lp ℝ 2 (volume : Measure ℝ))) := by
  let e := (castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) restrict_top_volume_eq).toHomeomorph
  have hd : Dense (Set.range (W1p0.valueL (mu := (volume : Measure ℝ))
      (Omega := (⊤ : Opens ℝ)) (p := 2))) :=
    W1p0.denseRange_valueL_two (mu := (volume : Measure ℝ)) (Omega := (⊤ : Opens ℝ))
  intro y
  have hy : e.symm y ∈ closure (Set.range (W1p0.valueL (mu := (volume : Measure ℝ))
      (Omega := (⊤ : Opens ℝ)) (p := 2))) := hd (e.symm y)
  have him : y ∈ closure (e '' Set.range (W1p0.valueL (mu := (volume : Measure ℝ))
      (Omega := (⊤ : Opens ℝ)) (p := 2))) :=
    image_closure_subset_closure_image e.continuous ⟨e.symm y, hy, e.apply_symm_apply y⟩
  refine closure_mono ?_ him
  rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
  refine mem_domain_realLineDerivPMap_iff.mpr ⟨u.val, ?_⟩
  rw [h1ValueL_def, comp_apply, W1p0.valueL_apply]
  rfl

private theorem mem_adjoint_domain_realLineDerivPMap_iff {v : Lp ℝ 2 (volume : Measure ℝ)} :
    v ∈ (realLineDerivPMap†).domain ↔ ∃ w : W1p (volume : Measure ℝ) ⊤ 2, h1ValueL w = v := by
  constructor
  · intro hv
    set g : Lp ℝ 2 (volume : Measure ℝ) := realLineDerivPMap† ⟨v, hv⟩
    have hpair : ∀ u : W1p (volume : Measure ℝ) ⊤ 2,
        inner ℝ g (h1ValueL u) = inner ℝ v (h1DerivL u) := fun u ↦ by
      have h := LinearPMap.adjoint_isFormalAdjoint dense_domain_realLineDerivPMap
        ⟨v, hv⟩ ⟨h1ValueL u, mem_domain_realLineDerivPMap_iff.mpr ⟨u, rfl⟩⟩
      rwa [realLineDerivPMap_apply rfl] at h
    have hv_loc : LocallyIntegrableOn (v : ℝ → ℝ) (⊤ : Opens ℝ) (volume : Measure ℝ) :=
      ((Lp.memLp v).locallyIntegrable (by norm_num)).locallyIntegrableOn _
    have hg_loc : LocallyIntegrableOn (fun x ↦ -g x) (⊤ : Opens ℝ) (volume : Measure ℝ) :=
      (((Lp.memLp (-g)).locallyIntegrable (by norm_num)).congr
        (Lp.coeFn_neg g)).locallyIntegrableOn _
    have hline : HasWeakLineDerivOn (volume : Measure ℝ) ⊤ (v : ℝ → ℝ) (fun x ↦ -g x) 1 := by
      refine hasWeakLineDerivOn_iff_testFunction.mpr ⟨inferInstance, hv_loc, hg_loc, fun φ ↦ ?_⟩
      have hu := hpair (W1p.ofTestFunctionₗ volume ⊤ 2 φ)
      rw [L2.inner_def, L2.inner_def] at hu
      have h1 : ∫ x, inner ℝ (g x) (h1ValueL (W1p.ofTestFunctionₗ volume ⊤ 2 φ) x) =
          ∫ x, (φ : ℝ → ℝ) x * g x :=
        integral_congr_ae ((h1ValueL_ofTestFunction_ae φ).mono fun x hx ↦ by
          simp only [RCLike.inner_apply, conj_trivial, hx])
      have h2 : ∫ x, inner ℝ (v x) (h1DerivL (W1p.ofTestFunctionₗ volume ⊤ 2 φ) x) =
          ∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 • v x :=
        integral_congr_ae ((h1DerivL_ofTestFunction_ae φ).mono fun x hx ↦ by
          dsimp only
          rw [(φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv,
            fderiv_apply_one_eq_deriv]
          simp only [RCLike.inner_apply, conj_trivial, hx, smul_eq_mul])
      rw [h1, h2] at hu
      have hneg : ∫ x, (φ : ℝ → ℝ) x • (-g x) = -(∫ x, (φ : ℝ → ℝ) x * g x) := by
        simpa only [smul_eq_mul, mul_neg] using integral_neg (fun x ↦ (φ : ℝ → ℝ) x * g x)
      rw [hneg, neg_neg, hu]
    have hfderiv : HasWeakFDerivOn (volume : Measure ℝ) ⊤
        ((castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) restrict_top_volume_eq).symm v)
        (fun x ↦ innerSL ℝ (((castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2)
          restrict_top_volume_eq).symm (-g)) x)) := by
      refine hasWeakFDerivOn_iff.mpr fun t ↦ ?_
      have hs : HasWeakLineDerivOn (volume : Measure ℝ) ⊤ (v : ℝ → ℝ) (t • fun x ↦ -g x) t := by
        simpa only [smul_eq_mul, mul_one] using hline.smul_direction t
      refine (hs.congr_ae ?_).congr_ae_deriv ?_
      · exact Eventually.of_forall fun x ↦ by rw [castLpₗᵢ_symm, coeFn_castLpₗᵢ]
      · filter_upwards [(Lp.coeFn_neg g).filter_mono (ae_mono restrict_top_volume_eq.le)] with x hx
        rw [castLpₗᵢ_symm, coeFn_castLpₗᵢ]
        simp only [Pi.smul_apply, smul_eq_mul, innerSL_apply_apply, RCLike.inner_apply,
          conj_trivial, hx, Pi.neg_apply]
    refine ⟨W1p.mk ((castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) restrict_top_volume_eq).symm v)
      ((castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) restrict_top_volume_eq).symm (-g)) hfderiv, ?_⟩
    rw [h1ValueL_def, comp_apply, W1p.value_mk]
    exact (castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) restrict_top_volume_eq).apply_symm_apply v
  · rintro ⟨w, rfl⟩
    refine LinearPMap.mem_adjoint_domain_of_exists _ ⟨-h1DerivL w, fun u ↦ ?_⟩
    obtain ⟨u', hu'⟩ := mem_domain_realLineDerivPMap_iff.mp u.property
    rw [realLineDerivPMap_apply hu', ← hu', inner_neg_left,
      inner_h1DerivL_eq_neg_inner w u', neg_neg]

private theorem adjoint_realLineDerivPMap_apply {v : (realLineDerivPMap†).domain}
    {w : W1p (volume : Measure ℝ) ⊤ 2} (h : h1ValueL w = v) :
    realLineDerivPMap† v = -h1DerivL w :=
  LinearPMap.adjoint_apply_eq dense_domain_realLineDerivPMap v fun u ↦ by
    obtain ⟨u', hu'⟩ := mem_domain_realLineDerivPMap_iff.mp u.property
    rw [realLineDerivPMap_apply hu', ← hu', ← h, inner_neg_left,
      inner_h1DerivL_eq_neg_inner w u', neg_neg]

/-- **The one-dimensional negative Laplacian `-d²/dx²` on `L²(ℝ)`** as an unbounded partial linear
operator with domain `H²(ℝ)` (`LinearMap.range h2ValueL.toLinearMap`). -/
def realLineNegLaplacianPMap :
    Lp ℝ 2 (volume : Measure ℝ) →ₗ.[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  (LinearMap.range ((h2ValueL.prod (-h2SecondDerivL) :
    Wkp (volume : Measure ℝ) ⊤ 2 2 →L[ℝ] _) :
      Wkp (volume : Measure ℝ) ⊤ 2 2 →ₗ[ℝ] _)).toLinearPMap

private theorem graph_realLineNegLaplacianPMap :
    realLineNegLaplacianPMap.graph = LinearMap.range ((h2ValueL.prod (-h2SecondDerivL) :
      Wkp (volume : Measure ℝ) ⊤ 2 2 →L[ℝ] _) :
        Wkp (volume : Measure ℝ) ⊤ 2 2 →ₗ[ℝ] _) := by
  refine Submodule.toLinearPMap_graph_eq _ fun ⟨x, y⟩ ⟨u, h⟩ hx0 ↦ ?_
  simp only [coe_coe, ContinuousLinearMap.prod_apply, neg_apply, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hu : u = 0 := h2ValueL_injective (by rwa [map_zero])
  simp [hu]

theorem mem_graph_realLineNegLaplacianPMap_iff
    {p : Lp ℝ 2 (volume : Measure ℝ) × Lp ℝ 2 (volume : Measure ℝ)} :
    p ∈ realLineNegLaplacianPMap.graph ↔
      ∃ u : Wkp (volume : Measure ℝ) ⊤ 2 2, h2ValueL u = p.1 ∧ -h2SecondDerivL u = p.2 := by
  rw [graph_realLineNegLaplacianPMap, LinearMap.mem_range]
  simp only [coe_coe, ContinuousLinearMap.prod_apply, neg_apply, Prod.ext_iff]

theorem mem_domain_realLineNegLaplacianPMap_iff {f : Lp ℝ 2 (volume : Measure ℝ)} :
    f ∈ realLineNegLaplacianPMap.domain ↔
      ∃ u : Wkp (volume : Measure ℝ) ⊤ 2 2, h2ValueL u = f := by
  rw [LinearPMap.mem_domain_iff]; simp only [mem_graph_realLineNegLaplacianPMap_iff]
  exact ⟨fun ⟨_, u, hu, _⟩ ↦ ⟨u, hu⟩, fun ⟨u, hu⟩ ↦ ⟨_, u, hu, rfl⟩⟩

/-- The domain of `realLineNegLaplacianPMap` equals `LinearMap.range h2ValueL.toLinearMap`. -/
theorem domain_realLineNegLaplacianPMap_eq :
    realLineNegLaplacianPMap.domain = LinearMap.range h2ValueL.toLinearMap := by
  ext f; exact mem_domain_realLineNegLaplacianPMap_iff

theorem h2ValueL_mem_domain_realLineNegLaplacianPMap (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    h2ValueL u ∈ realLineNegLaplacianPMap.domain :=
  mem_domain_realLineNegLaplacianPMap_iff.mpr ⟨u, rfl⟩

theorem realLineNegLaplacianPMap_apply {f : realLineNegLaplacianPMap.domain}
    {u : Wkp (volume : Measure ℝ) ⊤ 2 2} (h : h2ValueL u = f) :
    realLineNegLaplacianPMap f = -h2SecondDerivL u := by
  obtain ⟨v, hv, hd⟩ := mem_graph_realLineNegLaplacianPMap_iff.mp (LinearPMap.mem_graph _ f)
  rw [← h2ValueL_injective (hv.trans h.symm)]; exact hd.symm

@[grind =] theorem realLineNegLaplacianPMap_apply_h2ValueL
    (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    realLineNegLaplacianPMap ⟨h2ValueL u, h2ValueL_mem_domain_realLineNegLaplacianPMap u⟩ =
      -h2SecondDerivL u :=
  realLineNegLaplacianPMap_apply rfl

private theorem realLineNegLaplacianPMap_eq_adjointComp :
    realLineNegLaplacianPMap = realLineDerivPMap.adjointComp := by
  have hdom : realLineNegLaplacianPMap.domain = realLineDerivPMap.adjointComp.domain := by
    ext f; rw [mem_domain_realLineNegLaplacianPMap_iff, LinearPMap.mem_adjointComp_domain]
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨mem_domain_realLineDerivPMap_iff.mpr ⟨h2ToH1L u, rfl⟩, ?_⟩
      rw [realLineDerivPMap_apply (u := h2ToH1L u) rfl]
      exact mem_adjoint_domain_realLineDerivPMap_iff.mpr
        ⟨h2DerivToH1L u, h1ValueL_h2DerivToH1L u⟩
    · rintro ⟨hf, hdf⟩
      obtain ⟨u, rfl⟩ := mem_domain_realLineDerivPMap_iff.mp hf
      rw [realLineDerivPMap_apply (u := u) rfl] at hdf
      obtain ⟨v, hv⟩ := mem_adjoint_domain_realLineDerivPMap_iff.mp hdf
      exact ⟨h2MkOfH1Deriv u v hv, h2ValueL_h2MkOfH1Deriv u v hv⟩
  refine LinearPMap.ext hdom fun x hx hy ↦ ?_
  obtain ⟨u, hu⟩ := mem_domain_realLineNegLaplacianPMap_iff.mp hx
  rw [realLineNegLaplacianPMap_apply hu, LinearPMap.adjointComp_apply]
  have hd : realLineDerivPMap ⟨x, LinearPMap.adjointComp_domain_le _ hy⟩ = h2DerivL u :=
    realLineDerivPMap_apply (u := h2ToH1L u) (by
      change h1ValueL (h2ToH1L u) = x; rw [← h2ValueL_apply, hu])
  symm
  refine (adjoint_realLineDerivPMap_apply (w := h2DerivToH1L u) ?_).trans ?_
  · exact (h1ValueL_h2DerivToH1L u).trans hd.symm
  · rw [h1DerivL_h2DerivToH1L]

/-- **Self-adjointness of `-d²/dx²` on `L²(ℝ)`** via von Neumann's theorem (`D† D`). -/
theorem isSelfAdjoint_realLineNegLaplacianPMap : IsSelfAdjoint realLineNegLaplacianPMap := by
  rw [realLineNegLaplacianPMap_eq_adjointComp]
  exact LinearPMap.isSelfAdjoint_adjointComp realLineDerivPMap
    isClosed_realLineDerivPMap dense_domain_realLineDerivPMap

/-- **Closedness of `-d²/dx²` on `L²(ℝ)`**. -/
theorem isClosed_realLineNegLaplacianPMap : realLineNegLaplacianPMap.IsClosed :=
  isSelfAdjoint_realLineNegLaplacianPMap.isClosed

/-- **Dense domain**: `H²(ℝ)` is dense in `L²(ℝ)`. -/
theorem dense_domain_realLineNegLaplacianPMap :
    Dense (realLineNegLaplacianPMap.domain : Set (Lp ℝ 2 (volume : Measure ℝ))) := by
  rw [realLineNegLaplacianPMap_eq_adjointComp]
  exact LinearPMap.dense_adjointComp_domain realLineDerivPMap
    isClosed_realLineDerivPMap dense_domain_realLineDerivPMap

/-- **Symmetry (`IsFormalAdjoint`) of `-d²/dx²` on `L²(ℝ)`**. -/
theorem isFormalAdjoint_realLineNegLaplacianPMap :
    realLineNegLaplacianPMap.IsFormalAdjoint realLineNegLaplacianPMap :=
  isSelfAdjoint_realLineNegLaplacianPMap.isFormalAdjoint

/-- **Nonnegativity of `-d²/dx²` on `L²(ℝ)`**: `0 ≤ ⟪-u'', u⟫_{L²} = ‖u'‖_{L²}²`. -/
theorem inner_realLineNegLaplacianPMap_nonneg (x : realLineNegLaplacianPMap.domain) :
    0 ≤ inner ℝ (realLineNegLaplacianPMap x) (x : Lp ℝ 2 (volume : Measure ℝ)) := by
  obtain ⟨u, hu⟩ := mem_domain_realLineNegLaplacianPMap_iff.mp x.property
  rw [realLineNegLaplacianPMap_apply hu, ← hu, inner_neg_left, inner_h2SecondDerivL_self, neg_neg]
  exact sq_nonneg _

private theorem norm_shift_realLineNegLaplacianPMap_ge {c : ℝ}
    (x : realLineNegLaplacianPMap.domain) :
    c * ‖(x : Lp ℝ 2 (volume : Measure ℝ))‖ ≤
      ‖(-c : ℝ) • (x : Lp ℝ 2 (volume : Measure ℝ)) - realLineNegLaplacianPMap x‖ := by
  by_cases hx : (x : Lp ℝ 2 (volume : Measure ℝ)) = 0
  · simp [hx]
  have hxpos : 0 < ‖(x : Lp ℝ 2 (volume : Measure ℝ))‖ := norm_pos_iff.mpr hx
  have h1 : c * ‖(x : Lp ℝ 2 (volume : Measure ℝ))‖ ^ 2 ≤
      inner ℝ (c • (x : Lp ℝ 2 (volume : Measure ℝ)) + realLineNegLaplacianPMap x)
        (x : Lp ℝ 2 (volume : Measure ℝ)) := by
    rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    linarith [inner_realLineNegLaplacianPMap_nonneg x]
  have hcs := real_inner_le_norm
    (c • (x : Lp ℝ 2 (volume : Measure ℝ)) + realLineNegLaplacianPMap x)
    (x : Lp ℝ 2 (volume : Measure ℝ))
  have heq : ‖(-c : ℝ) • (x : Lp ℝ 2 (volume : Measure ℝ)) - realLineNegLaplacianPMap x‖ =
      ‖c • (x : Lp ℝ 2 (volume : Measure ℝ)) + realLineNegLaplacianPMap x‖ := by
    rw [← norm_neg]; congr 1; simp [neg_smul, sub_eq_add_neg, add_comm]
  rw [heq]; nlinarith

/-- **Resolvent set contains `(-∞, 0)`**: for every `c > 0`, `-c ∈ ρ(-d²/dx²)`. -/
theorem neg_mem_resolventSet_realLineNegLaplacianPMap {c : ℝ} (hc : 0 < c) :
    (-c : ℝ) ∈ realLineNegLaplacianPMap.continuousResolventSet :=
  isSelfAdjoint_realLineNegLaplacianPMap.mem_continuousResolventSet_of_norm_le hc
    norm_shift_realLineNegLaplacianPMap_ge

/-- **Sharp resolvent norm bound**: `‖(-d²/dx² + c)⁻¹‖ ≤ c⁻¹` for every `c > 0`. -/
theorem norm_resolvent_realLineNegLaplacianPMap_le {c : ℝ} (hc : 0 < c) :
    ‖realLineNegLaplacianPMap.resolvent (-c : ℝ)‖ ≤ c⁻¹ :=
  isSelfAdjoint_realLineNegLaplacianPMap.norm_resolvent_le_of_norm_le hc
    norm_shift_realLineNegLaplacianPMap_ge

/-- **Inverse norm bound for `-d²/dx² + c`**: `‖u‖_{L²} ≤ c⁻¹ ‖-u'' + c u‖_{L²}` for `c > 0`. -/
theorem norm_le_inv_mul_norm_realLineNegLaplacian_add_smul {c : ℝ} (hc : 0 < c)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    ‖h2ValueL u‖ ≤ c⁻¹ * ‖-h2SecondDerivL u + c • h2ValueL u‖ := by
  have h := norm_shift_realLineNegLaplacianPMap_ge (c := c)
    ⟨h2ValueL u, h2ValueL_mem_domain_realLineNegLaplacianPMap u⟩
  rw [realLineNegLaplacianPMap_apply_h2ValueL] at h
  have heq : ‖(-c : ℝ) • h2ValueL u - -h2SecondDerivL u‖ =
      ‖-h2SecondDerivL u + c • h2ValueL u‖ := by
    rw [← norm_neg]; congr 1; simp [neg_smul, sub_eq_add_neg, add_comm]
  rw [heq] at h; exact (le_inv_mul_iff₀ hc).mpr h

/-- **Bijectivity of `-d²/dx² + c : H²(ℝ) → L²(ℝ)`** for every `c > 0`. -/
theorem bijective_realLineNegLaplacian_add_smul {c : ℝ} (hc : 0 < c) :
    Function.Bijective
      (fun u : Wkp (volume : Measure ℝ) ⊤ 2 2 ↦ -h2SecondDerivL u + c • h2ValueL u) := by
  constructor
  · intro u v huv
    have hdiff : -h2SecondDerivL (u - v) + c • h2ValueL (u - v) = 0 := by
      rw [map_sub, map_sub, smul_sub]
      calc -(h2SecondDerivL u - h2SecondDerivL v) + (c • h2ValueL u - c • h2ValueL v)
          = (-h2SecondDerivL u + c • h2ValueL u) - (-h2SecondDerivL v + c • h2ValueL v) := by abel
        _ = 0 := sub_eq_zero.mpr huv
    have hnorm := norm_le_inv_mul_norm_realLineNegLaplacian_add_smul hc (u - v)
    rw [hdiff, norm_zero, mul_zero] at hnorm
    exact sub_eq_zero.mp (h2ValueL_injective (by rw [map_zero]; exact norm_le_zero_iff.mp hnorm))
  · intro y
    have hz := neg_mem_resolventSet_realLineNegLaplacianPMap hc
    obtain ⟨u, hu⟩ := mem_domain_realLineNegLaplacianPMap_iff.mp
      (LinearPMap.resolvent_mem_domain hz (-y))
    refine ⟨u, ?_⟩
    have happ := LinearPMap.smul_sub_apply_resolvent hz (-y)
    rw [realLineNegLaplacianPMap_apply hu, ← hu] at happ
    have h3 : -((-c : ℝ) • h2ValueL u - -h2SecondDerivL u) = y := by rw [happ, neg_neg]
    simpa [neg_smul, sub_eq_add_neg, add_comm] using h3

/-! ### Quasilinear divergence operator `g(u) = (u² u')' = 2 u (u')² + u² u''` -/

/-- **Quasilinear divergence operator** `g : H²(ℝ) → L²(ℝ)` given by
`g(u) = (u² u')' = 2 u (u')² + u² u''`. -/
def quasilinearDivMap (u : Wkp (volume : Measure ℝ) ⊤ 2 2) : Lp ℝ 2 (volume : Measure ℝ) :=
  (2 : ℝ) • lpInftyMulL2 (h2ToLInftyL u) (lpInftyMulL2 (h2DerivToLInftyL u) (h2DerivL u)) +
    lpInftyMulL2 (lpInftyMulInfty (h2ToLInftyL u) (h2ToLInftyL u)) (h2SecondDerivL u)

theorem quasilinearDivMap_def (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    quasilinearDivMap u =
      (2 : ℝ) • lpInftyMulL2 (h2ToLInftyL u) (lpInftyMulL2 (h2DerivToLInftyL u) (h2DerivL u)) +
        lpInftyMulL2 (lpInftyMulInfty (h2ToLInftyL u) (h2ToLInftyL u)) (h2SecondDerivL u) := (rfl)

@[simp, grind =] theorem quasilinearDivMap_zero : quasilinearDivMap 0 = 0 := by
  simp [quasilinearDivMap_def]

private abbrev qTerm1 (a b c : Wkp (volume : Measure ℝ) ⊤ 2 2) : Lp ℝ 2 (volume : Measure ℝ) :=
  lpInftyMulL2 (h2ToLInftyL a) (lpInftyMulL2 (h2DerivToLInftyL b) (h2DerivL c))

private abbrev qTerm2 (a b c : Wkp (volume : Measure ℝ) ⊤ 2 2) : Lp ℝ 2 (volume : Measure ℝ) :=
  lpInftyMulL2 (lpInftyMulInfty (h2ToLInftyL a) (h2ToLInftyL b)) (h2SecondDerivL c)

private theorem qTerm1_ae (a b c : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    (qTerm1 a b c : ℝ → ℝ) =ᵐ[volume] fun x ↦ h2ValueL a x * (h2DerivL b x * h2DerivL c x) := by
  filter_upwards [lpInftyMulL2_ae (h2ToLInftyL a) (lpInftyMulL2 (h2DerivToLInftyL b) (h2DerivL c)),
    lpInftyMulL2_ae (h2DerivToLInftyL b) (h2DerivL c),
    h2ToLInftyL_ae_eq a, h2DerivToLInftyL_ae_eq b] with x h1 h2 ha hb
  rw [h1, h2, ha, hb]

private theorem qTerm2_ae (a b c : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    (qTerm2 a b c : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ h2ValueL a x * h2ValueL b x * h2SecondDerivL c x := by
  filter_upwards [lpInftyMulL2_ae (lpInftyMulInfty (h2ToLInftyL a) (h2ToLInftyL b))
      (h2SecondDerivL c), lpInftyMulInfty_ae (h2ToLInftyL a) (h2ToLInftyL b),
    h2ToLInftyL_ae_eq a, h2ToLInftyL_ae_eq b] with x h1 h2 ha hb
  rw [h1, h2, ha, hb]

private lemma qTerm1_swap_bc (a b c : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    qTerm1 a b c = qTerm1 a c b :=
  Lp.ext <| by filter_upwards [qTerm1_ae a b c, qTerm1_ae a c b] with x h1 h2; rw [h1, h2]; ring

private lemma qTerm2_swap_ab (a b c : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    qTerm2 a b c = qTerm2 b a c := by
  simp only [qTerm2, lpInftyMulInfty_comm (h2ToLInftyL a) (h2ToLInftyL b)]

/-- Almost-everywhere pointwise formula for `quasilinearDivMap u`. -/
theorem quasilinearDivMap_ae (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    (quasilinearDivMap u : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ 2 * h2ValueL u x * (h2DerivL u x) ^ 2 +
        (h2ValueL u x) ^ 2 * h2SecondDerivL u x := by
  rw [quasilinearDivMap_def]
  filter_upwards [Lp.coeFn_add ((2 : ℝ) • qTerm1 u u u) (qTerm2 u u u),
    Lp.coeFn_smul (2 : ℝ) (qTerm1 u u u), qTerm1_ae u u u, qTerm2_ae u u u] with x ha hs h1 h2
  rw [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, h1, h2]; ring

private lemma contDiff_clm_bilinear {X E F G : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E →L[ℝ] F →L[ℝ] G) {f : X → E} {g : X → F}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ B (f x) (g x)) := (B.contDiff.comp hf).clm_apply hg

/-- Smoothness (`C^∞`) of `quasilinearDivMap : H²(ℝ) → L²(ℝ)`. -/
theorem contDiff_quasilinearDivMap : ContDiff ℝ (⊤ : ℕ∞) quasilinearDivMap :=
  ((contDiff_clm_bilinear lpInftyMulL2 h2ToLInftyL.contDiff
    (contDiff_clm_bilinear lpInftyMulL2 h2DerivToLInftyL.contDiff h2DerivL.contDiff)).const_smul
    (2 : ℝ)).add
    (contDiff_clm_bilinear lpInftyMulL2
      (contDiff_clm_bilinear lpInftyMulInfty h2ToLInftyL.contDiff h2ToLInftyL.contDiff)
      h2SecondDerivL.contDiff)

private lemma hasFDerivAt_clm_bilinear {X E F G : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E →L[ℝ] F →L[ℝ] G) {f : X → E} {g : X → F} {f' : X →L[ℝ] E} {g' : X →L[ℝ] F} {x : X}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y ↦ B (f y) (g y)) ((B.flip (g x)).comp f' + (B (f x)).comp g') x := by
  have heq : (B.flip (g x)).comp f' + (B (f x)).comp g' =
      (B (f x)).comp g' + (B.comp f').flip (g x) := by ext v; exact add_comm _ _
  rw [heq]; exact (B.hasFDerivAt.comp x hf).clm_apply hg

private def dQuasilinearDivCLM (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    Wkp (volume : Measure ℝ) ⊤ 2 2 →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  (2 : ℝ) • ((lpInftyMulL2.flip (lpInftyMulL2 (h2DerivToLInftyL u) (h2DerivL u))).comp
    h2ToLInftyL) +
  (4 : ℝ) • ((lpInftyMulL2 (h2ToLInftyL u)).comp
    ((lpInftyMulL2 (h2DerivToLInftyL u)).comp h2DerivL)) +
  (2 : ℝ) • (((lpInftyMulL2.flip (h2SecondDerivL u)).comp
    (lpInftyMulInfty (h2ToLInftyL u))).comp h2ToLInftyL) +
  (lpInftyMulL2 (lpInftyMulInfty (h2ToLInftyL u) (h2ToLInftyL u))).comp h2SecondDerivL

private theorem hasFDerivAt_quasilinearDivMap (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    HasFDerivAt quasilinearDivMap (dQuasilinearDivCLM u) u := by
  have hd1 := hasFDerivAt_clm_bilinear lpInftyMulL2
    (h2DerivToLInftyL.hasFDerivAt (x := u)) (h2DerivL.hasFDerivAt (x := u))
  have hd2 := hasFDerivAt_clm_bilinear lpInftyMulL2 (h2ToLInftyL.hasFDerivAt (x := u)) hd1
  have hd3 := hasFDerivAt_clm_bilinear lpInftyMulInfty
    (h2ToLInftyL.hasFDerivAt (x := u)) (h2ToLInftyL.hasFDerivAt (x := u))
  have hd4 := hasFDerivAt_clm_bilinear lpInftyMulL2 hd3 (h2SecondDerivL.hasFDerivAt (x := u))
  have hsum := (hd2.const_smul (2 : ℝ)).add hd4
  convert hsum using 1
  · funext y; exact quasilinearDivMap_def y
  · refine ContinuousLinearMap.ext fun v ↦ ?_
    unfold dQuasilinearDivCLM
    simp only [add_apply, smul_apply, comp_apply, flip_apply]
    have h1 : lpInftyMulL2 (h2ToLInftyL u) (lpInftyMulL2 (h2DerivToLInftyL v) (h2DerivL u)) =
        lpInftyMulL2 (h2ToLInftyL u) (lpInftyMulL2 (h2DerivToLInftyL u) (h2DerivL v)) :=
      qTerm1_swap_bc u v u
    rw [map_add, map_add, h1, lpInftyMulInfty_comm (h2ToLInftyL v) (h2ToLInftyL u), add_apply]
    module

/-- Explicit first Fréchet derivative formula for `quasilinearDivMap` in `L²(ℝ)`:
`Dg(u)[v] = 2 v (u')² + 4 u u' v' + 2 u v u'' + u² v''`. -/
theorem fderiv_quasilinearDivMap_apply (u v : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    fderiv ℝ quasilinearDivMap u v =
      (2 : ℝ) • lpInftyMulL2 (h2ToLInftyL v) (lpInftyMulL2 (h2DerivToLInftyL u) (h2DerivL u)) +
      (4 : ℝ) • lpInftyMulL2 (h2ToLInftyL u) (lpInftyMulL2 (h2DerivToLInftyL u) (h2DerivL v)) +
      (2 : ℝ) • lpInftyMulL2 (lpInftyMulInfty (h2ToLInftyL u) (h2ToLInftyL v))
        (h2SecondDerivL u) +
      lpInftyMulL2 (lpInftyMulInfty (h2ToLInftyL u) (h2ToLInftyL u)) (h2SecondDerivL v) := by
  rw [(hasFDerivAt_quasilinearDivMap u).fderiv]; rfl

/-- The first Fréchet derivative of `quasilinearDivMap` vanishes at `0`. -/
@[grind =] theorem fderiv_quasilinearDivMap_zero : fderiv ℝ quasilinearDivMap 0 = 0 := by
  ext v; rw [fderiv_quasilinearDivMap_apply]; simp

/-- Almost-everywhere pointwise formula for `fderiv ℝ quasilinearDivMap u v`. -/
theorem fderiv_quasilinearDivMap_ae (u v : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    (fderiv ℝ quasilinearDivMap u v : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ 2 * h2ValueL v x * (h2DerivL u x) ^ 2 +
        4 * h2ValueL u x * h2DerivL u x * h2DerivL v x +
        2 * h2ValueL u x * h2ValueL v x * h2SecondDerivL u x +
        (h2ValueL u x) ^ 2 * h2SecondDerivL v x := by
  rw [fderiv_quasilinearDivMap_apply]
  filter_upwards [
    Lp.coeFn_add ((2 : ℝ) • qTerm1 v u u + (4 : ℝ) • qTerm1 u u v + (2 : ℝ) • qTerm2 u v u)
      (qTerm2 u u v),
    Lp.coeFn_add ((2 : ℝ) • qTerm1 v u u + (4 : ℝ) • qTerm1 u u v) ((2 : ℝ) • qTerm2 u v u),
    Lp.coeFn_add ((2 : ℝ) • qTerm1 v u u) ((4 : ℝ) • qTerm1 u u v),
    Lp.coeFn_smul (2 : ℝ) (qTerm1 v u u), Lp.coeFn_smul (4 : ℝ) (qTerm1 u u v),
    Lp.coeFn_smul (2 : ℝ) (qTerm2 u v u),
    qTerm1_ae v u u, qTerm1_ae u u v, qTerm2_ae u v u, qTerm2_ae u u v] with
    x ha3 ha2 ha1 hs1 hs2 hs3 h1 h2 h3 h4
  simp only [ha3, ha2, ha1, hs1, hs2, hs3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1, h2, h3, h4]
  ring

private lemma hasFDerivAt_postcomp {X E F G : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E →L[ℝ] F) {g : X → F →L[ℝ] G} {g' : X →L[ℝ] F →L[ℝ] G} {x : X}
    (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y ↦ (g y).comp L) (((compL ℝ E F G).flip L).comp g') x :=
  ((compL ℝ E F G).flip L).hasFDerivAt.comp x hg

private lemma hasFDerivAt_precomp {X E F G : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : X → E →L[ℝ] F} {g : X → F →L[ℝ] G}
    {f' : X →L[ℝ] E →L[ℝ] F} {g' : X →L[ℝ] F →L[ℝ] G} {x : X}
    (hg : HasFDerivAt g g' x) (hf : HasFDerivAt f f' x) :
    HasFDerivAt (fun y ↦ (g y).comp (f y))
      (((compL ℝ E F G).flip (f x)).comp g' + (compL ℝ E F G (g x)).comp f') x :=
  hasFDerivAt_clm_bilinear (compL ℝ E F G) hg hf

private theorem hasFDerivAt_dQuasilinearDivCLM (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    ∃ L : Wkp (volume : Measure ℝ) ⊤ 2 2 →L[ℝ]
      Wkp (volume : Measure ℝ) ⊤ 2 2 →L[ℝ] Lp ℝ 2 (volume : Measure ℝ),
      HasFDerivAt dQuasilinearDivCLM L u ∧
      ∀ v w : Wkp (volume : Measure ℝ) ⊤ 2 2,
        L v w = (4 : ℝ) • (qTerm1 u v w + qTerm1 v w u + qTerm1 w u v) +
          (2 : ℝ) • (qTerm2 u v w + qTerm2 u w v + qTerm2 v w u) := by
  have hd_t1 := hasFDerivAt_postcomp h2ToLInftyL <|
    lpInftyMulL2.flip.hasFDerivAt.comp u <| hasFDerivAt_clm_bilinear lpInftyMulL2
      (h2DerivToLInftyL.hasFDerivAt (x := u)) (h2DerivL.hasFDerivAt (x := u))
  have hd_t2 := hasFDerivAt_precomp
    (lpInftyMulL2.hasFDerivAt.comp u (h2ToLInftyL.hasFDerivAt (x := u)))
    (hasFDerivAt_postcomp h2DerivL
      (lpInftyMulL2.hasFDerivAt.comp u (h2DerivToLInftyL.hasFDerivAt (x := u))))
  have hd_t3 := hasFDerivAt_postcomp h2ToLInftyL <| hasFDerivAt_precomp
    (lpInftyMulL2.flip.hasFDerivAt.comp u (h2SecondDerivL.hasFDerivAt (x := u)))
    (lpInftyMulInfty.hasFDerivAt.comp u (h2ToLInftyL.hasFDerivAt (x := u)))
  have hd_t4 := hasFDerivAt_postcomp h2SecondDerivL <|
    lpInftyMulL2.hasFDerivAt.comp u <| hasFDerivAt_clm_bilinear lpInftyMulInfty
      (h2ToLInftyL.hasFDerivAt (x := u)) (h2ToLInftyL.hasFDerivAt (x := u))
  have hall := (((hd_t1.const_smul (2 : ℝ)).add (hd_t2.const_smul (4 : ℝ))).add
    (hd_t3.const_smul (2 : ℝ))).add hd_t4
  refine ⟨_, hall, fun v w ↦ ?_⟩
  simp only [add_apply, smul_apply, comp_apply, flip_apply, compL_apply, Function.comp_apply]
  have e1 : lpInftyMulL2 (h2ToLInftyL w)
      (lpInftyMulL2 (h2DerivToLInftyL v) (h2DerivL u) +
        lpInftyMulL2 (h2DerivToLInftyL u) (h2DerivL v)) = qTerm1 w u v + qTerm1 w u v := by
    rw [map_add]; exact congrArg₂ (· + ·) (qTerm1_swap_bc w v u) rfl
  have e2 : lpInftyMulL2 (h2ToLInftyL v) (lpInftyMulL2 (h2DerivToLInftyL u) (h2DerivL w)) =
      qTerm1 v w u := qTerm1_swap_bc v u w
  have e3 : lpInftyMulL2 (h2ToLInftyL u) (lpInftyMulL2 (h2DerivToLInftyL v) (h2DerivL w)) =
      qTerm1 u v w := rfl
  have e4 : lpInftyMulL2 (lpInftyMulInfty (h2ToLInftyL u) (h2ToLInftyL w)) (h2SecondDerivL v) =
      qTerm2 u w v := rfl
  have e5 : lpInftyMulL2 (lpInftyMulInfty (h2ToLInftyL v) (h2ToLInftyL w)) (h2SecondDerivL u) =
      qTerm2 v w u := rfl
  have e6 : lpInftyMulL2 (lpInftyMulInfty (h2ToLInftyL v) (h2ToLInftyL u) +
      lpInftyMulInfty (h2ToLInftyL u) (h2ToLInftyL v)) (h2SecondDerivL w) =
      qTerm2 u v w + qTerm2 u v w := by
    rw [map_add, add_apply]; exact congrArg₂ (· + ·) (qTerm2_swap_ab v u w) rfl
  rw [e1, e2, e3, e4, e5, e6]; module

/-- Explicit second Fréchet derivative formula for `quasilinearDivMap` in `L²(ℝ)`:
`D²g(u)[v, w] = 4 (u v' w' + v w' u' + w u' v') + 2 (u v w'' + u w v'' + v w u'')`. -/
theorem fderiv_fderiv_quasilinearDivMap_apply (u v w : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    fderiv ℝ (fderiv ℝ quasilinearDivMap) u v w =
      (4 : ℝ) •
        (lpInftyMulL2 (h2ToLInftyL u) (lpInftyMulL2 (h2DerivToLInftyL v) (h2DerivL w)) +
         lpInftyMulL2 (h2ToLInftyL v) (lpInftyMulL2 (h2DerivToLInftyL w) (h2DerivL u)) +
         lpInftyMulL2 (h2ToLInftyL w) (lpInftyMulL2 (h2DerivToLInftyL u) (h2DerivL v))) +
      (2 : ℝ) •
        (lpInftyMulL2 (lpInftyMulInfty (h2ToLInftyL u) (h2ToLInftyL v)) (h2SecondDerivL w) +
         lpInftyMulL2 (lpInftyMulInfty (h2ToLInftyL u) (h2ToLInftyL w)) (h2SecondDerivL v) +
         lpInftyMulL2 (lpInftyMulInfty (h2ToLInftyL v) (h2ToLInftyL w)) (h2SecondDerivL u)) := by
  have hclm : fderiv ℝ quasilinearDivMap = dQuasilinearDivCLM := by
    ext x y; rw [(hasFDerivAt_quasilinearDivMap x).fderiv]
  rw [hclm]
  obtain ⟨L, hL, hL_eq⟩ := hasFDerivAt_dQuasilinearDivCLM u
  rw [hL.fderiv]; exact hL_eq v w

/-- Almost-everywhere pointwise formula for `fderiv ℝ (fderiv ℝ quasilinearDivMap) u v w`. -/
theorem fderiv_fderiv_quasilinearDivMap_ae (u v w : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    (fderiv ℝ (fderiv ℝ quasilinearDivMap) u v w : ℝ → ℝ) =ᵐ[volume]
      fun x ↦
        4 * (h2ValueL u x * h2DerivL v x * h2DerivL w x +
             h2ValueL v x * h2DerivL w x * h2DerivL u x +
             h2ValueL w x * h2DerivL u x * h2DerivL v x) +
        2 * (h2ValueL u x * h2ValueL v x * h2SecondDerivL w x +
             h2ValueL u x * h2ValueL w x * h2SecondDerivL v x +
             h2ValueL v x * h2ValueL w x * h2SecondDerivL u x) := by
  rw [fderiv_fderiv_quasilinearDivMap_apply]
  filter_upwards [
    Lp.coeFn_add ((4 : ℝ) • (qTerm1 u v w + qTerm1 v w u + qTerm1 w u v))
      ((2 : ℝ) • (qTerm2 u v w + qTerm2 u w v + qTerm2 v w u)),
    Lp.coeFn_smul (4 : ℝ) (qTerm1 u v w + qTerm1 v w u + qTerm1 w u v),
    Lp.coeFn_smul (2 : ℝ) (qTerm2 u v w + qTerm2 u w v + qTerm2 v w u),
    Lp.coeFn_add (qTerm1 u v w + qTerm1 v w u) (qTerm1 w u v),
    Lp.coeFn_add (qTerm1 u v w) (qTerm1 v w u),
    Lp.coeFn_add (qTerm2 u v w + qTerm2 u w v) (qTerm2 v w u),
    Lp.coeFn_add (qTerm2 u v w) (qTerm2 u w v),
    qTerm1_ae u v w, qTerm1_ae v w u, qTerm1_ae w u v,
    qTerm2_ae u v w, qTerm2_ae u w v, qTerm2_ae v w u] with
    x hsum hs4 hs2 ha23 ha12 hb23 hb12 p1 p2 p3 q1 q2 q3
  simp only [hsum, hs4, hs2, ha23, ha12, hb23, hb12, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    p1, p2, p3, q1, q2, q3]; ring

private def h1Prod (a b : W1p (volume : Measure ℝ) ⊤ 2) : W1p (volume : Measure ℝ) ⊤ 2 :=
  W1p.mul (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0)) finrank_real_lt_two
    (a : W1p (volume : Measure ℝ) ⊤ ((2 : ℝ≥0) : ℝ≥0∞))
    (b : W1p (volume : Measure ℝ) ⊤ ((2 : ℝ≥0) : ℝ≥0∞))

private theorem h1ValueL_h1Prod_ae (a b : W1p (volume : Measure ℝ) ⊤ 2) :
    (h1ValueL (h1Prod a b) : ℝ → ℝ) =ᵐ[volume] fun x ↦ h1ValueL a x * h1ValueL b x := by
  let a' : W1p (volume : Measure ℝ) ⊤ ((2 : ℝ≥0) : ℝ≥0∞) := a
  let b' : W1p (volume : Measure ℝ) ⊤ ((2 : ℝ≥0) : ℝ≥0∞) := b
  filter_upwards [W1p.value_mul_ae (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0))
      finrank_real_lt_two a' b',
    W1p.value_ae_eq_morreyRepresentative (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0)) a'
      finrank_real_lt_two,
    W1p.value_ae_eq_morreyRepresentative (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0)) b'
      finrank_real_lt_two] with x hm ha hb
  have hv : h1ValueL (h1Prod a b) x =
      W1p.value (W1p.mul (p := (2 : ℝ≥0)) finrank_real_lt_two a' b') x :=
    coeFn_h1ValueL _ x
  rw [hv, hm, ← ha, ← hb]
  exact congrArg₂ (· * ·) (coeFn_h1ValueL a x).symm (coeFn_h1ValueL b x).symm

private theorem h1DerivL_h1Prod_ae (a b : W1p (volume : Measure ℝ) ⊤ 2) :
    (h1DerivL (h1Prod a b) : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ h1ValueL a x * h1DerivL b x + h1ValueL b x * h1DerivL a x := by
  let a' : W1p (volume : Measure ℝ) ⊤ ((2 : ℝ≥0) : ℝ≥0∞) := a
  let b' : W1p (volume : Measure ℝ) ⊤ ((2 : ℝ≥0) : ℝ≥0∞) := b
  filter_upwards [W1p.gradient_mul_ae (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0))
      finrank_real_lt_two a' b',
    W1p.value_ae_eq_morreyRepresentative (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0)) a'
      finrank_real_lt_two,
    W1p.value_ae_eq_morreyRepresentative (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0)) b'
      finrank_real_lt_two] with x hm ha hb
  have hg : h1DerivL (h1Prod a b) x =
      W1p.gradient (W1p.mul (p := (2 : ℝ≥0)) finrank_real_lt_two a' b') x := coeFn_h1DerivL _ x
  rw [hg, hm, ← ha, ← hb]
  simp only [smul_eq_mul]
  exact congrArg₂ (· + ·)
    (congrArg₂ (· * ·) (coeFn_h1ValueL a x).symm (coeFn_h1DerivL b x).symm)
    (congrArg₂ (· * ·) (coeFn_h1ValueL b x).symm (coeFn_h1DerivL a x).symm)

private abbrev h1TripleProd (a b c : W1p (volume : Measure ℝ) ⊤ 2) :
    W1p (volume : Measure ℝ) ⊤ 2 := h1Prod (h1Prod a b) c

private theorem h1ValueL_h1TripleProd_ae (a b c : W1p (volume : Measure ℝ) ⊤ 2) :
    (h1ValueL (h1TripleProd a b c) : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ h1ValueL a x * h1ValueL b x * h1ValueL c x := by
  filter_upwards [h1ValueL_h1Prod_ae (h1Prod a b) c, h1ValueL_h1Prod_ae a b] with x h1 h2
  rw [h1, h2]

private theorem h1DerivL_h1TripleProd_ae (a b c : W1p (volume : Measure ℝ) ⊤ 2) :
    (h1DerivL (h1TripleProd a b c) : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ h1DerivL a x * h1ValueL b x * h1ValueL c x +
        h1ValueL a x * h1DerivL b x * h1ValueL c x +
        h1ValueL a x * h1ValueL b x * h1DerivL c x := by
  filter_upwards [h1DerivL_h1Prod_ae (h1Prod a b) c, h1ValueL_h1Prod_ae a b,
    h1DerivL_h1Prod_ae a b] with x h1 h2 h3
  rw [h1, h2, h3]; ring

private theorem integral_testFunction_of_h1 (F : W1p (volume : Measure ℝ) ⊤ 2)
    {g h : ℝ → ℝ} (hg : (h1DerivL F : ℝ → ℝ) =ᵐ[volume] g)
    (hh : (h1ValueL F : ℝ → ℝ) =ᵐ[volume] h) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ∫ x, (φ : ℝ → ℝ) x * g x = -∫ x, deriv (φ : ℝ → ℝ) x * h x := by
  have h1 := integral_congr_ae (hg.symm.mono fun x hx ↦ congrArg ((φ : ℝ → ℝ) x * ·) hx)
  have h2 := integral_congr_ae (hh.symm.mono fun x hx ↦ congrArg (deriv (φ : ℝ → ℝ) x * ·) hx)
  rw [h1, h2, integral_deriv_mul_h1ValueL F φ, neg_neg]

private abbrev h1TripleH2 (a b c : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    W1p (volume : Measure ℝ) ⊤ 2 :=
  h1TripleProd (h2ToH1L a) (h2ToH1L b) (h2DerivToH1L c)

private lemma h1ValueL_h2DerivToH1L_pt (u : Wkp (volume : Measure ℝ) ⊤ 2 2) (x : ℝ) :
    h1ValueL (h2DerivToH1L u) x = h2DerivL u x :=
  congrFun (congrArg (fun f : Lp ℝ 2 (volume : Measure ℝ) ↦ (f : ℝ → ℝ))
    (h1ValueL_h2DerivToH1L u)) x

private lemma h1DerivL_h2DerivToH1L_pt (u : Wkp (volume : Measure ℝ) ⊤ 2 2) (x : ℝ) :
    h1DerivL (h2DerivToH1L u) x = h2SecondDerivL u x :=
  congrFun (congrArg (fun f : Lp ℝ 2 (volume : Measure ℝ) ↦ (f : ℝ → ℝ))
    (h1DerivL_h2DerivToH1L u)) x

private theorem h1TripleH2_value_ae (a b c : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    (h1ValueL (h1TripleH2 a b c) : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ h2ValueL a x * h2ValueL b x * h2DerivL c x :=
  (h1ValueL_h1TripleProd_ae (h2ToH1L a) (h2ToH1L b) (h2DerivToH1L c)).mono fun x hx ↦
    hx.trans (congrArg (h2ValueL a x * h2ValueL b x * ·) (h1ValueL_h2DerivToH1L_pt c x))

private theorem h1TripleH2_deriv_ae (a b c : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    (h1DerivL (h1TripleH2 a b c) : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ h2DerivL a x * h2ValueL b x * h2DerivL c x +
        h2ValueL a x * h2DerivL b x * h2DerivL c x +
        h2ValueL a x * h2ValueL b x * h2SecondDerivL c x :=
  (h1DerivL_h1TripleProd_ae (h2ToH1L a) (h2ToH1L b) (h2DerivToH1L c)).mono fun x hx ↦
    hx.trans (congrArg₂ (· + ·)
      (congrArg₂ (· + ·)
        (congrArg (h2DerivL a x * h2ValueL b x * ·) (h1ValueL_h2DerivToH1L_pt c x))
        (congrArg (h2ValueL a x * h2DerivL b x * ·) (h1ValueL_h2DerivToH1L_pt c x)))
      (congrArg (h2ValueL a x * h2ValueL b x * ·) (h1DerivL_h2DerivToH1L_pt c x)))

/-- Divergence-form identity for `quasilinearDivMap u`:
`∫ φ · g(u) = -∫ φ' · (u² u')` for every test function `φ ∈ 𝓓(⊤, ℝ)`. -/
theorem integral_quasilinearDivMap_testFunction (u : Wkp (volume : Measure ℝ) ⊤ 2 2)
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ∫ x, (φ : ℝ → ℝ) x * quasilinearDivMap u x =
      -∫ x, deriv (φ : ℝ → ℝ) x * ((h2ValueL u x) ^ 2 * h2DerivL u x) := by
  refine integral_testFunction_of_h1 (h1TripleH2 u u u) ?_ ?_ φ
  · filter_upwards [h1TripleH2_deriv_ae u u u, quasilinearDivMap_ae u] with x hx hq
    rw [hx, hq]; ring
  · filter_upwards [h1TripleH2_value_ae u u u] with x hx
    rw [hx]; ring

/-- Divergence-form identity for `Dg(u)[v]`: weak derivative of `2 u u' v + u² v'` against
`φ ∈ 𝓓(⊤, ℝ)`. -/
theorem integral_fderiv_quasilinearDivMap_testFunction (u v : Wkp (volume : Measure ℝ) ⊤ 2 2)
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ∫ x, (φ : ℝ → ℝ) x * fderiv ℝ quasilinearDivMap u v x =
      -∫ x, deriv (φ : ℝ → ℝ) x *
        (2 * h2ValueL u x * h2DerivL u x * h2ValueL v x +
          (h2ValueL u x) ^ 2 * h2DerivL v x) := by
  refine integral_testFunction_of_h1
    ((2 : ℝ) • h1TripleH2 u v u + h1TripleH2 u u v) ?_ ?_ φ
  · rw [map_add, map_smul]
    filter_upwards [Lp.coeFn_add ((2 : ℝ) • h1DerivL (h1TripleH2 u v u))
        (h1DerivL (h1TripleH2 u u v)),
      Lp.coeFn_smul (2 : ℝ) (h1DerivL (h1TripleH2 u v u)),
      h1TripleH2_deriv_ae u v u, h1TripleH2_deriv_ae u u v,
      fderiv_quasilinearDivMap_ae u v] with x ha hs h1 h2 hq
    rw [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, h1, h2, hq]; ring
  · rw [map_add, map_smul]
    filter_upwards [Lp.coeFn_add ((2 : ℝ) • h1ValueL (h1TripleH2 u v u))
        (h1ValueL (h1TripleH2 u u v)),
      Lp.coeFn_smul (2 : ℝ) (h1ValueL (h1TripleH2 u v u)),
      h1TripleH2_value_ae u v u, h1TripleH2_value_ae u u v] with x ha hs h1 h2
    rw [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, h1, h2]; ring

/-- Divergence-form identity for `D²g(u)[v, w]`: weak derivative of
`2 v w u' + 2 u (v' w + v w')` against `φ ∈ 𝓓(⊤, ℝ)`. -/
theorem integral_fderiv_fderiv_quasilinearDivMap_testFunction
    (u v w : Wkp (volume : Measure ℝ) ⊤ 2 2) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ∫ x, (φ : ℝ → ℝ) x * fderiv ℝ (fderiv ℝ quasilinearDivMap) u v w x =
      -∫ x, deriv (φ : ℝ → ℝ) x *
        (2 * h2ValueL v x * h2ValueL w x * h2DerivL u x +
          2 * h2ValueL u x * (h2DerivL v x * h2ValueL w x + h2ValueL v x * h2DerivL w x)) := by
  refine integral_testFunction_of_h1
    ((2 : ℝ) • (h1TripleH2 v w u + h1TripleH2 u w v + h1TripleH2 u v w)) ?_ ?_ φ
  · rw [map_smul, map_add, map_add]
    filter_upwards [Lp.coeFn_smul (2 : ℝ)
        (h1DerivL (h1TripleH2 v w u) + h1DerivL (h1TripleH2 u w v) + h1DerivL (h1TripleH2 u v w)),
      Lp.coeFn_add (h1DerivL (h1TripleH2 v w u) + h1DerivL (h1TripleH2 u w v))
        (h1DerivL (h1TripleH2 u v w)),
      Lp.coeFn_add (h1DerivL (h1TripleH2 v w u)) (h1DerivL (h1TripleH2 u w v)),
      h1TripleH2_deriv_ae v w u, h1TripleH2_deriv_ae u w v, h1TripleH2_deriv_ae u v w,
      fderiv_fderiv_quasilinearDivMap_ae u v w] with x hs ha2 ha1 h1 h2 h3 hq
    rw [hs, Pi.smul_apply, smul_eq_mul, ha2, Pi.add_apply, ha1, Pi.add_apply, h1, h2, h3, hq]; ring
  · rw [map_smul, map_add, map_add]
    filter_upwards [Lp.coeFn_smul (2 : ℝ)
        (h1ValueL (h1TripleH2 v w u) + h1ValueL (h1TripleH2 u w v) + h1ValueL (h1TripleH2 u v w)),
      Lp.coeFn_add (h1ValueL (h1TripleH2 v w u) + h1ValueL (h1TripleH2 u w v))
        (h1ValueL (h1TripleH2 u v w)),
      Lp.coeFn_add (h1ValueL (h1TripleH2 v w u)) (h1ValueL (h1TripleH2 u w v)),
      h1TripleH2_value_ae v w u, h1TripleH2_value_ae u w v, h1TripleH2_value_ae u v w] with
      x hs ha2 ha1 h1 h2 h3
    rw [hs, Pi.smul_apply, smul_eq_mul, ha2, Pi.add_apply, ha1, Pi.add_apply, h1, h2, h3]; ring

/-! ### Non-vacuity witness (`x ↦ exp (-x²)`) -/

private lemma hasDerivAt_gaussian (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2)) (-2 * x * Real.exp (-x ^ 2)) x := by
  have h := ((hasDerivAt_pow 2 x).neg).exp
  convert h using 1
  simp only [Pi.neg_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring

private lemma deriv_gaussian_eq :
    deriv (fun x : ℝ ↦ Real.exp (-x ^ 2)) = fun x : ℝ ↦ -2 * x * Real.exp (-x ^ 2) := by
  ext x; exact (hasDerivAt_gaussian x).deriv

private lemma deriv2_gaussian_eq :
    deriv (deriv (fun x : ℝ ↦ Real.exp (-x ^ 2))) =
      fun x : ℝ ↦ (4 * x ^ 2 - 2) * Real.exp (-x ^ 2) := by
  rw [deriv_gaussian_eq]; ext x
  have h1 : HasDerivAt (fun t : ℝ ↦ -2 * t) (-2) x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul (-2 : ℝ)
  have heq : (fun t : ℝ ↦ -2 * t * Real.exp (-t ^ 2)) =
      (fun t : ℝ ↦ -2 * t) * (fun t : ℝ ↦ Real.exp (-t ^ 2)) := rfl
  rw [heq, (h1.mul (hasDerivAt_gaussian x)).deriv]; ring

private lemma memLp_pow_mul_gaussian (k : ℕ) :
    MemLp (fun x : ℝ ↦ x ^ k * Real.exp (-x ^ 2)) 2 (volume : Measure ℝ) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  have hs : (-1 : ℝ) < ((2 * k : ℕ) : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (2 * k)]
  refine (integrable_rpow_mul_exp_neg_mul_sq (b := (2 : ℝ)) (by norm_num) hs).congr
    (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [Real.rpow_natCast, mul_pow, ← pow_mul, mul_comm k 2]
  congr 1; rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring

private lemma memLp_gaussian :
    MemLp (fun x : ℝ ↦ Real.exp (-x ^ 2)) 2 (volume : Measure ℝ) := by
  simpa using memLp_pow_mul_gaussian 0

private lemma memLp_deriv_gaussian :
    MemLp (deriv (fun x : ℝ ↦ Real.exp (-x ^ 2))) 2 (volume : Measure ℝ) := by
  rw [deriv_gaussian_eq]
  exact ((memLp_pow_mul_gaussian 1).const_mul (-2 : ℝ)).ae_eq
    (Eventually.of_forall fun x ↦ by simp [mul_assoc])

private lemma memLp_deriv2_gaussian :
    MemLp (deriv (deriv (fun x : ℝ ↦ Real.exp (-x ^ 2)))) 2 (volume : Measure ℝ) := by
  rw [deriv2_gaussian_eq]
  exact ((memLp_pow_mul_gaussian 2).const_mul (4 : ℝ) |>.sub
    (memLp_gaussian.const_mul (2 : ℝ))).ae_eq
    (Eventually.of_forall fun x ↦ by dsimp only [Pi.sub_apply]; ring)

/-- Explicit nontrivial Gaussian witness `x ↦ exp (-x²)` in `H²(ℝ)`. -/
def realLineGaussianH2 : Wkp (volume : Measure ℝ) ⊤ 2 2 :=
  h2OfContDiff (by fun_prop) memLp_gaussian memLp_deriv_gaussian memLp_deriv2_gaussian

/-- Almost-everywhere value representative of `realLineGaussianH2`. -/
theorem h2ValueL_realLineGaussianH2_ae :
    (h2ValueL realLineGaussianH2 : ℝ → ℝ) =ᵐ[volume] fun x ↦ Real.exp (-x ^ 2) :=
  h2ValueL_h2OfContDiff_ae _ _ _ _

/-- Almost-everywhere first weak-derivative representative of `realLineGaussianH2`. -/
theorem h2DerivL_realLineGaussianH2_ae :
    (h2DerivL realLineGaussianH2 : ℝ → ℝ) =ᵐ[volume] fun x ↦ -2 * x * Real.exp (-x ^ 2) := by
  have h := h2DerivL_h2OfContDiff_ae (f := fun x : ℝ ↦ Real.exp (-x ^ 2))
    (by fun_prop) memLp_gaussian memLp_deriv_gaussian memLp_deriv2_gaussian
  rwa [deriv_gaussian_eq] at h

/-- Almost-everywhere second weak-derivative representative of `realLineGaussianH2`. -/
theorem h2SecondDerivL_realLineGaussianH2_ae :
    (h2SecondDerivL realLineGaussianH2 : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ (4 * x ^ 2 - 2) * Real.exp (-x ^ 2) := by
  have h := h2SecondDerivL_h2OfContDiff_ae (f := fun x : ℝ ↦ Real.exp (-x ^ 2))
    (by fun_prop) memLp_gaussian memLp_deriv_gaussian memLp_deriv2_gaussian
  rwa [deriv2_gaussian_eq] at h

/-- The Gaussian witness `realLineGaussianH2` is nonzero in `H²(ℝ)`. -/
theorem realLineGaussianH2_ne_zero : realLineGaussianH2 ≠ 0 := fun h ↦ by
  have hae : (fun x : ℝ ↦ Real.exp (-x ^ 2)) =ᵐ[volume] (0 : ℝ → ℝ) :=
    h2ValueL_realLineGaussianH2_ae.symm.trans (by
      rw [h, map_zero]; exact Lp.coeFn_zero ℝ 2 volume)
  have h0 := congrFun
    ((Continuous.ae_eq_iff_eq (volume : Measure ℝ) (by fun_prop) continuous_zero).mp hae) 0
  simp at h0

/-- The Gaussian witness `realLineGaussianH2` has strictly positive `H²(ℝ)` norm. -/
theorem norm_realLineGaussianH2_pos : 0 < ‖realLineGaussianH2‖ :=
  norm_pos_iff.mpr realLineGaussianH2_ne_zero

/-- Nontriviality of the quasilinear divergence operator:
`quasilinearDivMap realLineGaussianH2 ≠ 0`. -/
theorem quasilinearDivMap_realLineGaussianH2_ne_zero :
    quasilinearDivMap realLineGaussianH2 ≠ 0 := fun h ↦ by
  let f : ℝ → ℝ := fun x ↦
    2 * Real.exp (-x ^ 2) * (-2 * x * Real.exp (-x ^ 2)) ^ 2 +
      (Real.exp (-x ^ 2)) ^ 2 * ((4 * x ^ 2 - 2) * Real.exp (-x ^ 2))
  have hae : f =ᵐ[volume] (0 : ℝ → ℝ) := by
    filter_upwards [quasilinearDivMap_ae realLineGaussianH2, h2ValueL_realLineGaussianH2_ae,
      h2DerivL_realLineGaussianH2_ae, h2SecondDerivL_realLineGaussianH2_ae,
      (show (quasilinearDivMap realLineGaussianH2 : ℝ → ℝ) =ᵐ[volume] (0 : ℝ → ℝ) by
        rw [h]; exact Lp.coeFn_zero ℝ 2 volume)] with x hq hv hd hd2 h0
    calc f x = 2 * h2ValueL realLineGaussianH2 x * (h2DerivL realLineGaussianH2 x) ^ 2 +
            (h2ValueL realLineGaussianH2 x) ^ 2 * h2SecondDerivL realLineGaussianH2 x := by
          simp only [f, hv, hd, hd2]
      _ = quasilinearDivMap realLineGaussianH2 x := hq.symm
      _ = 0 := h0
  have h0 := congrFun
    ((Continuous.ae_eq_iff_eq (volume : Measure ℝ) (by fun_prop) continuous_zero).mp hae) 0
  norm_num [f] at h0

end TauCeti
