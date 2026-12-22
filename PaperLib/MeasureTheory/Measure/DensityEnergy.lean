/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.UniformSpace.Compact

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Semicontinuity.Basic

/-!
# L² Radon–Nikodym Density Energy, Homeomorphism Inverse Convergence, and Partition Averages

This module provides general measure-theoretic and uniform-topological infrastructure on compact
metric spaces with finite Borel measures:

1. **Uniform convergence of homeomorphism inverses**: on a compact uniform space, uniform
   convergence `f_i → f` of homeomorphisms along any filter `l` forces uniform convergence
   `f_i⁻¹ → f⁻¹` of their inverses (`Homeomorph.tendstoUniformly_symm_of_tendstoUniformly`).
2. **Weak convergence of pushforward finite measures**: uniform convergence of continuous maps
   (and in particular of homeomorphism inverses) implies weak convergence of pushforward finite
   measures in `MeasureTheory.FiniteMeasure`
   (`MeasureTheory.FiniteMeasure.tendsto_map_of_tendstoUniformly`,
   `MeasureTheory.FiniteMeasure.tendsto_map_symm_of_tendstoUniformly`).
3. **L² Radon–Nikodym density energy**: for finite Borel measures `μ, ν` on a measurable space,
   `MeasureTheory.Measure.sqDensityEnergy μ ν : ℝ≥0∞` equals `∫⁻ x, (μ.rnDeriv ν x) ^ 2 ∂ν`
   when `μ ≪ ν` and `⊤` otherwise. We prove the energy-gap identity
   `(sqDensityEnergy μ ν).toReal - (ν univ).toReal = ∫ x, ((μ.rnDeriv ν x).toReal - 1) ^ 2 ∂ν`
   when `μ univ = ν univ`, characterize equality `sqDensityEnergy μ ν = ν univ ↔ μ = ν`, establish
   the Legendre–Fenchel dual representation over `C(X, ℝ)` on compact metric Borel spaces
   (`MeasureTheory.Measure.sqDensityEnergy_eq_iSup_continuousMap`), and deduce **weak lower
   semicontinuity** of `μ ↦ sqDensityEnergy μ ν` on `FiniteMeasure X`
   (`MeasureTheory.FiniteMeasure.lowerSemicontinuous_sqDensityEnergy`).
4. **Finite-partition averaging (`partitionAvg`) in L²**: for a finite measurable partition
   `Q : ι → Set X`, we define the piecewise-constant averaging operator
   `MeasureTheory.partitionAvg ν Q u`, prove its `L²`-contraction and Pythagorean orthogonality
   `∫ u² = ∫ (partitionAvg u)² + ∫ (u - partitionAvg u)²`, and prove `L²`-convergence
   `partitionAvg → u` as the maximum cell diameter tends to `0` on compact metric spaces.

## Main declarations

* `Homeomorph.tendstoUniformly_symm_of_uniformContinuous_symm`,
  `Homeomorph.tendstoUniformly_symm_of_tendstoUniformly`: uniform convergence of inverses of
  homeomorphisms along any filter.
* `MeasureTheory.FiniteMeasure.tendsto_map_of_tendstoUniformly`,
  `MeasureTheory.FiniteMeasure.tendsto_map_symm_of_tendstoUniformly`: weak convergence of
  pushforward finite measures under uniform convergence of continuous maps and homeomorphisms.
* `MeasureTheory.Measure.sqDensityEnergy`, `MeasureTheory.Measure.sqDensityEnergy_eq_lintegral`,
  `MeasureTheory.Measure.sqDensityEnergy_of_not_ac`,
  `MeasureTheory.Measure.toReal_sqDensityEnergy_sub_eq_integral_sq_sub_one`,
  `MeasureTheory.Measure.sqDensityEnergy_eq_measure_univ_iff`,
  `MeasureTheory.Measure.sqDensityEnergy_eq_iSup_continuousMap`,
  `MeasureTheory.FiniteMeasure.lowerSemicontinuous_sqDensityEnergy`: `L²` Radon–Nikodym density
  energy, energy-gap identity, Legendre–Fenchel duality, and weak lower semicontinuity.
* `MeasureTheory.partitionAvg`, `MeasureTheory.integral_sq_partitionAvg_le`,
  `MeasureTheory.integral_sq_eq_integral_sq_partitionAvg_add`,
  `MeasureTheory.exists_delta_integral_sq_partitionAvg_sub_lt`: finite-partition averaging, `L²`
  contraction, Pythagorean orthogonality, and mesh-refinement `L²` convergence.
* `MeasureTheory.exists_sqDensityEnergy_lt_top_and_eq_top`: positive and negative witnesses on
  nontrivial compact metric spaces.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction Uniformity RealInnerProductSpace

/-! ### Uniform convergence of homeomorphism inverses -/

section HomeomorphInverseUniform

variable {ι X Y : Type*}

/-- If `f_i → f` uniformly along a filter `l` between uniform spaces, and `f⁻¹` is uniformly
continuous, then `f_i⁻¹ → f⁻¹` uniformly along `l`. -/
theorem Homeomorph.tendstoUniformly_symm_of_uniformContinuous_symm
    [UniformSpace X] [UniformSpace Y] {l : Filter ι} {f_i : ι → X ≃ₜ Y} {f : X ≃ₜ Y}
    (hlim : TendstoUniformly (fun i x ↦ f_i i x) f l)
    (huc : UniformContinuous f.symm) :
    TendstoUniformly (fun i y ↦ (f_i i).symm y) f.symm l := by
  intro U hU
  have hV : (Prod.map f.symm f.symm) ⁻¹' U ∈ 𝓤 Y := huc hU
  filter_upwards [hlim _ (symm_le_uniformity hV)] with i hi y
  have hy := hi ((f_i i).symm y)
  simp only [mem_preimage, Prod.swap_prod_mk, Prod.map_apply,
    Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply] at hy
  exact hy

/-- On a compact uniform space `X`, uniform convergence `f_i → f` of homeomorphisms `X ≃ₜ Y` along
any filter `l` implies uniform convergence `f_i⁻¹ → f⁻¹` of their inverses. -/
theorem Homeomorph.tendstoUniformly_symm_of_tendstoUniformly
    [UniformSpace X] [CompactSpace X] [UniformSpace Y]
    {l : Filter ι} {f_i : ι → X ≃ₜ Y} {f : X ≃ₜ Y}
    (hlim : TendstoUniformly (fun i x ↦ f_i i x) f l) :
    TendstoUniformly (fun i y ↦ (f_i i).symm y) f.symm l := by
  have : CompactSpace Y := f.compactSpace
  exact Homeomorph.tendstoUniformly_symm_of_uniformContinuous_symm hlim
    (CompactSpace.uniformContinuous_of_continuous f.symm.continuous)

end HomeomorphInverseUniform

/-! ### Weak convergence of pushforward finite measures -/

section WeakConvergencePushforward

namespace MeasureTheory.FiniteMeasure

variable {ι X Y : Type*}
  [UniformSpace X] [MeasurableSpace X] [BorelSpace X]
  [UniformSpace Y] [MeasurableSpace Y] [BorelSpace Y]

private lemma integral_map_continuousMap (μ : FiniteMeasure Y) (g : C(Y, X)) (φ : X →ᵇ ℝ) :
    ∫ x, φ x ∂(μ.map g : Measure X) = ∫ y, φ (g y) ∂(μ : Measure Y) := by
  rw [toMeasure_map, MeasureTheory.integral_map g.continuous.measurable.aemeasurable
    φ.continuous.aestronglyMeasurable]

/-- If continuous maps `g_i : Y → X` converge uniformly to `g : Y → X` along a filter `l` into a
compact uniform space `X`, then the pushforward finite measures `μ.map (g_i i)` converge weakly to
`μ.map g` in `FiniteMeasure X`. -/
theorem tendsto_map_of_tendstoUniformly [CompactSpace X] {l : Filter ι}
    {g_i : ι → C(Y, X)} {g : C(Y, X)}
    (hlim : TendstoUniformly (fun i y ↦ g_i i y) g l) (μ : FiniteMeasure Y) :
    Tendsto (fun i ↦ μ.map (g_i i)) l (𝓝 (μ.map g)) := by
  rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto]
  intro φ
  have hcomp : TendstoUniformly (fun i y ↦ φ (g_i i y)) (fun y ↦ φ (g y)) l :=
    (CompactSpace.uniformContinuous_of_continuous φ.continuous).comp_tendstoUniformly hlim
  rw [Metric.tendstoUniformly_iff] at hcomp
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_cases hμ0 : (μ : Measure Y) univ = 0
  · refine Eventually.of_forall fun i ↦ ?_
    have h0 : (μ : Measure Y) = 0 := Measure.measure_univ_eq_zero.mp hμ0
    rw [integral_map_continuousMap, integral_map_continuousMap, h0]
    simpa using hε
  · have hmass_pos : 0 < ((μ : Measure Y) univ).toReal :=
      ENNReal.toReal_pos hμ0 (measure_ne_top _ _)
    have hδ : 0 < ε / (2 * ((μ : Measure Y) univ).toReal) := by positivity
    filter_upwards [hcomp (ε / (2 * ((μ : Measure Y) univ).toReal)) hδ] with i hi
    have hint1 : Integrable (fun y ↦ φ (g_i i y)) (μ : Measure Y) :=
      (φ.compContinuous (g_i i)).integrable _
    have hint2 : Integrable (fun y ↦ φ (g y)) (μ : Measure Y) :=
      (φ.compContinuous g).integrable _
    rw [integral_map_continuousMap, integral_map_continuousMap, Real.dist_eq,
      ← integral_sub hint1 hint2]
    calc |∫ y, (φ (g_i i y) - φ (g y)) ∂(μ : Measure Y)|
        ≤ ∫ y, |φ (g_i i y) - φ (g y)| ∂(μ : Measure Y) := abs_integral_le_integral_abs
      _ ≤ ∫ _y, (ε / (2 * ((μ : Measure Y) univ).toReal)) ∂(μ : Measure Y) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (integrable_const _) (Eventually.of_forall fun y ↦ ?_)
          dsimp only
          rw [← Real.dist_eq, dist_comm]
          exact le_of_lt (hi y)
      _ = ((μ : Measure Y) univ).toReal * (ε / (2 * ((μ : Measure Y) univ).toReal)) := by
          simp [integral_const, smul_eq_mul, Measure.real]
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε

/-- If homeomorphisms `f_i : X ≃ₜ Y` converge uniformly to `f : X ≃ₜ Y` along a filter `l` with
`X` compact, then the inverse-pushforward finite measures `μ.map (f_i i).symm` converge weakly to
`μ.map f.symm` in `FiniteMeasure X`. -/
theorem tendsto_map_symm_of_tendstoUniformly [CompactSpace X] {l : Filter ι}
    {f_i : ι → X ≃ₜ Y} {f : X ≃ₜ Y}
    (hlim : TendstoUniformly (fun i x ↦ f_i i x) f l) (μ : FiniteMeasure Y) :
    Tendsto (fun i ↦ μ.map (f_i i).symm) l (𝓝 (μ.map f.symm)) :=
  tendsto_map_of_tendstoUniformly (g_i := fun i ↦ ⟨(f_i i).symm, (f_i i).symm.continuous⟩)
    (g := ⟨f.symm, f.symm.continuous⟩)
    (Homeomorph.tendstoUniformly_symm_of_tendstoUniformly hlim) μ

end MeasureTheory.FiniteMeasure

end WeakConvergencePushforward

/-! ### L² Radon–Nikodym density energy and weak lower semicontinuity -/

section SqDensityEnergy

namespace MeasureTheory.Measure

variable {X : Type*} [MeasurableSpace X]

/-- The `L²` Radon–Nikodym density energy `∫⁻ x, (dμ/dν)(x)² ∂ν` when `μ ≪ ν`, and `⊤`
otherwise. -/
def sqDensityEnergy (μ ν : Measure X) : ℝ≥0∞ :=
  @ite _ (μ ≪ ν) (Classical.propDecidable _) (∫⁻ x, (μ.rnDeriv ν x) ^ 2 ∂ν) ⊤

/-- Definitional formula for `Measure.sqDensityEnergy`. -/
theorem sqDensityEnergy_def (μ ν : Measure X) :
    sqDensityEnergy μ ν =
      @ite _ (μ ≪ ν) (Classical.propDecidable _) (∫⁻ x, (μ.rnDeriv ν x) ^ 2 ∂ν) ⊤ :=
  rfl

/-- When `μ ≪ ν`, `sqDensityEnergy μ ν` equals `∫⁻ x, (μ.rnDeriv ν x) ^ 2 ∂ν`. -/
@[simp, grind =]
theorem sqDensityEnergy_eq_lintegral {μ ν : Measure X} (h : μ ≪ ν) :
    sqDensityEnergy μ ν = ∫⁻ x, (μ.rnDeriv ν x) ^ 2 ∂ν := by
  simp [sqDensityEnergy, h]

/-- When `¬ μ ≪ ν`, `sqDensityEnergy μ ν = ⊤`. -/
@[simp, grind =]
theorem sqDensityEnergy_of_not_ac {μ ν : Measure X} (h : ¬ μ ≪ ν) :
    sqDensityEnergy μ ν = ⊤ := by
  simp [sqDensityEnergy, h]

/-- `sqDensityEnergy ν ν = ν univ` for any `σ`-finite measure `ν`. -/
@[simp]
theorem sqDensityEnergy_self (ν : Measure X) [SigmaFinite ν] :
    sqDensityEnergy ν ν = ν univ := by
  rw [sqDensityEnergy_eq_lintegral AbsolutelyContinuous.rfl]
  calc ∫⁻ x, (ν.rnDeriv ν x) ^ 2 ∂ν
      = ∫⁻ _x, (1 : ℝ≥0∞) ∂ν :=
        lintegral_congr_ae <| (ν.rnDeriv_self).mono fun x hx ↦ by simp [hx]
    _ = ν univ := by simp

/-- If `sqDensityEnergy μ ν < ⊤`, then `μ ≪ ν`. -/
theorem absolutelyContinuous_of_sqDensityEnergy_lt_top {μ ν : Measure X}
    (h : sqDensityEnergy μ ν < ⊤) : μ ≪ ν := by
  by_contra hnot
  rw [sqDensityEnergy_of_not_ac hnot] at h
  exact lt_irrefl _ h

/-- If `sqDensityEnergy μ ν < ⊤`, the real-valued Radon–Nikodym density `(μ.rnDeriv ν ·).toReal`
belongs to `L²(ν)`. -/
theorem memLp_toReal_rnDeriv_of_sqDensityEnergy_lt_top {μ ν : Measure X}
    (h : sqDensityEnergy μ ν < ⊤) :
    MemLp (fun x ↦ (μ.rnDeriv ν x).toReal) 2 ν := by
  have hac := absolutelyContinuous_of_sqDensityEnergy_lt_top h
  rw [sqDensityEnergy_eq_lintegral hac] at h
  have hmeas : AEStronglyMeasurable (fun x ↦ (μ.rnDeriv ν x).toReal) ν :=
    (μ.measurable_rnDeriv ν).ennreal_toReal.aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  refine ⟨hmeas.norm.pow 2, ?_⟩
  rw [HasFiniteIntegral]
  have hle : ∫⁻ x, ‖‖(μ.rnDeriv ν x).toReal‖ ^ 2‖ₑ ∂ν ≤ ∫⁻ x, (μ.rnDeriv ν x) ^ 2 ∂ν := by
    refine lintegral_mono fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal (sq_nonneg _), Real.norm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_pow ENNReal.toReal_nonneg]
    exact pow_le_pow_left ENNReal.ofReal_toReal_le 2
  exact lt_of_le_of_lt hle h

/-- When `sqDensityEnergy μ ν < ⊤` with `μ` and `ν` finite, `sqDensityEnergy μ ν` equals the
Bochner integral `ENNReal.ofReal (∫ x, ((μ.rnDeriv ν x).toReal) ^ 2 ∂ν)`. -/
theorem sqDensityEnergy_eq_ofReal_integral_sq {μ ν : Measure X}
    [IsFiniteMeasure μ] (h : sqDensityEnergy μ ν < ⊤) :
    sqDensityEnergy μ ν = ENNReal.ofReal (∫ x, ((μ.rnDeriv ν x).toReal) ^ 2 ∂ν) := by
  have hac := absolutelyContinuous_of_sqDensityEnergy_lt_top h
  rw [sqDensityEnergy_eq_lintegral hac,
    ofReal_integral_eq_lintegral_ofReal
      ((memLp_toReal_rnDeriv_of_sqDensityEnergy_lt_top h).integrable_sq)
      (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  refine lintegral_congr_ae ?_
  filter_upwards [μ.rnDeriv_lt_top ν] with x hx
  rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx.ne]

/-- Exact real-valued energy-gap identity: for finite measures `μ, ν` with `sqDensityEnergy μ ν < ⊤`
and equal total mass `μ univ = ν univ`,
`(sqDensityEnergy μ ν).toReal - (ν univ).toReal = ∫ x, ((μ.rnDeriv ν x).toReal - 1) ^ 2 ∂ν`. -/
theorem toReal_sqDensityEnergy_sub_eq_integral_sq_sub_one {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : sqDensityEnergy μ ν < ⊤) (hmass : μ univ = ν univ) :
    (sqDensityEnergy μ ν).toReal - (ν univ).toReal =
      ∫ x, ((μ.rnDeriv ν x).toReal - 1) ^ 2 ∂ν := by
  have hac := absolutelyContinuous_of_sqDensityEnergy_lt_top h
  have hmem := memLp_toReal_rnDeriv_of_sqDensityEnergy_lt_top h
  have hsq : Integrable (fun x ↦ ((μ.rnDeriv ν x).toReal) ^ 2) ν := hmem.integrable_sq
  have h1 : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal) ν :=
    hmem.integrable (by norm_num)
  have hc : Integrable (fun _ : X ↦ (1 : ℝ)) ν := integrable_const 1
  have hint_rn : ∫ x, (μ.rnDeriv ν x).toReal ∂ν = (ν univ).toReal := by
    have hmul := MeasureTheory.integral_toReal_rnDeriv_mul hac (f := fun _ : X ↦ (1 : ℝ))
    simpa [Measure.real, hmass] using hmul
  have hval : (sqDensityEnergy μ ν).toReal = ∫ x, ((μ.rnDeriv ν x).toReal) ^ 2 ∂ν := by
    rw [sqDensityEnergy_eq_ofReal_integral_sq h,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hexp : ∫ x, ((μ.rnDeriv ν x).toReal - 1) ^ 2 ∂ν =
      ∫ x, (((μ.rnDeriv ν x).toReal) ^ 2 - 2 * (μ.rnDeriv ν x).toReal + 1) ∂ν := by
    congr 1; ext x; ring
  have hstep1 : ∫ x, (((μ.rnDeriv ν x).toReal) ^ 2 - 2 * (μ.rnDeriv ν x).toReal + 1) ∂ν =
      ∫ x, (((μ.rnDeriv ν x).toReal) ^ 2 - 2 * (μ.rnDeriv ν x).toReal) ∂ν +
        ∫ _x, (1 : ℝ) ∂ν :=
    integral_add (f := fun x ↦ ((μ.rnDeriv ν x).toReal) ^ 2 - 2 * (μ.rnDeriv ν x).toReal)
      (g := fun _ ↦ (1 : ℝ)) (hsq.sub (h1.const_mul 2)) hc
  have hstep2 : ∫ x, (((μ.rnDeriv ν x).toReal) ^ 2 - 2 * (μ.rnDeriv ν x).toReal) ∂ν =
      ∫ x, ((μ.rnDeriv ν x).toReal) ^ 2 ∂ν - ∫ x, 2 * (μ.rnDeriv ν x).toReal ∂ν :=
    integral_sub (f := fun x ↦ ((μ.rnDeriv ν x).toReal) ^ 2)
      (g := fun x ↦ 2 * (μ.rnDeriv ν x).toReal) hsq (h1.const_mul 2)
  rw [hexp, hstep1, hstep2, integral_const_mul, hint_rn, integral_const, smul_eq_mul, mul_one,
    Measure.real, hval]
  ring

/-- For finite measures `μ, ν` of equal total mass `μ univ = ν univ`,
`ν univ ≤ sqDensityEnergy μ ν`. -/
theorem measure_univ_le_sqDensityEnergy {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hmass : μ univ = ν univ) :
    ν univ ≤ sqDensityEnergy μ ν := by
  by_cases h : sqDensityEnergy μ ν < ⊤
  · have hgap := toReal_sqDensityEnergy_sub_eq_integral_sq_sub_one h hmass
    have hnn : 0 ≤ (sqDensityEnergy μ ν).toReal - (ν univ).toReal := by
      rw [hgap]; exact integral_nonneg fun _ ↦ sq_nonneg _
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) h.ne).mp (sub_nonneg.mp hnn)
  · rw [not_lt, top_le_iff] at h
    rw [h]; exact le_top

/-- For finite measures `μ, ν` of equal total mass `μ univ = ν univ`,
`sqDensityEnergy μ ν = ν univ` if and only if `μ = ν`. -/
theorem sqDensityEnergy_eq_measure_univ_iff {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hmass : μ univ = ν univ) :
    sqDensityEnergy μ ν = ν univ ↔ μ = ν := by
  constructor
  · intro heq
    have hlt : sqDensityEnergy μ ν < ⊤ := heq.symm ▸ measure_lt_top ν univ
    have hac := absolutelyContinuous_of_sqDensityEnergy_lt_top hlt
    have hgap := toReal_sqDensityEnergy_sub_eq_integral_sq_sub_one hlt hmass
    rw [heq, sub_self] at hgap
    have hmem := memLp_toReal_rnDeriv_of_sqDensityEnergy_lt_top hlt
    have hint : Integrable (fun x ↦ ((μ.rnDeriv ν x).toReal - 1) ^ 2) ν :=
      (hmem.sub (memLp_const 1)).integrable_sq
    have hae : (fun x ↦ ((μ.rnDeriv ν x).toReal - 1) ^ 2) =ᵐ[ν] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint).mp hgap.symm
    have hrn : μ.rnDeriv ν =ᵐ[ν] 1 := by
      filter_upwards [hae, μ.rnDeriv_lt_top ν] with x hx hfin
      have hx1 : (μ.rnDeriv ν x).toReal = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
      rw [Pi.one_apply, ← ENNReal.ofReal_toReal hfin.ne, hx1, ENNReal.ofReal_one]
    calc μ = ν.withDensity (μ.rnDeriv ν) := (μ.withDensity_rnDeriv_eq ν hac).symm
      _ = ν.withDensity 1 := withDensity_congr_ae hrn
      _ = ν := by simp
  · rintro rfl
    exact sqDensityEnergy_self μ

/-- Elementary Legendre–Fenchel upper bound: for any continuous function `φ : C(X, ℝ)` on a compact
Borel space and any finite Borel measures `μ, ν`,
`ENNReal.ofReal (2 * ∫ x, φ x ∂μ - ∫ x, (φ x) ^ 2 ∂ν) ≤ sqDensityEnergy μ ν`. -/
theorem ofReal_dual_le_sqDensityEnergy [TopologicalSpace X] [CompactSpace X] [BorelSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (φ : C(X, ℝ)) :
    ENNReal.ofReal (2 * ∫ x, φ x ∂μ - ∫ x, (φ x) ^ 2 ∂ν) ≤ sqDensityEnergy μ ν := by
  by_cases hlt : sqDensityEnergy μ ν < ⊤
  · have hac := absolutelyContinuous_of_sqDensityEnergy_lt_top hlt
    have hmem := memLp_toReal_rnDeriv_of_sqDensityEnergy_lt_top hlt
    have hφ_mem : MemLp (fun x ↦ φ x) 2 ν :=
      φ.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hmul : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal * φ x) ν :=
      hmem.integrable_mul hφ_mem
    have hφsq : Integrable (fun x ↦ (φ x) ^ 2) ν := hφ_mem.integrable_sq
    have hrnsq : Integrable (fun x ↦ ((μ.rnDeriv ν x).toReal) ^ 2) ν := hmem.integrable_sq
    have hconv : ∫ x, φ x ∂μ = ∫ x, (μ.rnDeriv ν x).toReal * φ x ∂ν :=
      (MeasureTheory.integral_toReal_rnDeriv_mul hac (f := fun x ↦ φ x)).symm
    rw [sqDensityEnergy_eq_ofReal_integral_sq hlt]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hconv, ← integral_const_mul, ← integral_sub (hmul.const_mul 2) hφsq]
    refine integral_mono ((hmul.const_mul 2).sub hφsq) hrnsq fun x ↦ ?_
    have : 0 ≤ ((μ.rnDeriv ν x).toReal - φ x) ^ 2 := sq_nonneg _
    linarith
  · rw [not_lt, top_le_iff] at hlt
    rw [hlt]; exact le_top

private theorem ae_nonneg_of_inner_continuousMap_nonneg
    [MetricSpace X] [CompactSpace X] [BorelSpace X]
    {μ ν : Measure X} [IsFiniteMeasure ν]
    (g : Lp ℝ 2 ν)
    (hg_inner : ∀ φ : C(X, ℝ), ∫ x, φ x ∂μ = ∫ x, (g : X → ℝ) x * φ x ∂ν) :
    0 ≤ᵐ[ν] (g : X → ℝ) := by
  let ιL : C(X, ℝ) →ₗ[ℝ] Lp ℝ 2 ν := (ContinuousMap.toLp 2 ν ℝ).toLinearMap
  have hdense : DenseRange ιL :=
    ContinuousMap.toLp_denseRange (α := X) (E := ℝ) (𝕜 := ℝ) (p := 2) (μ := ν) (by norm_num)
  have hneg_zero : 0 ≤ ∫ x, max (-(g : X → ℝ) x) 0 * (g : X → ℝ) x ∂ν := by
    have hmem_neg : MemLp (fun x ↦ max (-(g : X → ℝ) x) 0) 2 ν :=
      ((Lp.memLp g).neg).sup (memLp_const 0)
    let h_lp : Lp ℝ 2 ν := hmem_neg.toLp _
    have hinner_ge : 0 ≤ @inner ℝ _ _ g h_lp := by
      have hdense_h : h_lp ∈ closure (Set.range ιL) := hdense h_lp
      rw [Metric.mem_closure_iff] at hdense_h
      by_contra hlt_zero
      push Not at hlt_zero
      set δ : ℝ := -@inner ℝ _ _ g h_lp
      have hδ : 0 < δ := neg_pos.mpr hlt_zero
      obtain ⟨_, ⟨φ, rfl⟩, hdist⟩ := hdense_h (δ / (2 * (‖g‖ + 1))) (by positivity)
      let φpos : C(X, ℝ) := ⟨fun x ↦ max (φ x) 0, φ.continuous.max continuous_const⟩
      have hdist_pos : ‖ιL φpos - h_lp‖ ≤ ‖ιL φ - h_lp‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
          ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          L2.inner_def, L2.inner_def]
        refine integral_mono_ae
          (((Lp.memLp (ιL φpos - h_lp)).integrable_sq).congr (by
            filter_upwards with x; simp [sq]))
          (((Lp.memLp (ιL φ - h_lp)).integrable_sq).congr (by
            filter_upwards with x; simp [sq])) ?_
        filter_upwards [Lp.coeFn_sub (ιL φpos) h_lp, Lp.coeFn_sub (ιL φ) h_lp,
          ContinuousMap.coeFn_toLp (p := 2) (μ := ν) (𝕜 := ℝ) φpos,
          ContinuousMap.coeFn_toLp (p := 2) (μ := ν) (𝕜 := ℝ) φ,
          hmem_neg.coeFn_toLp] with x h1 h2 h3 h4 h5
        simp only [RCLike.inner_apply, conj_trivial]
        rw [h1, h2, Pi.sub_apply, Pi.sub_apply,
          show (ιL φpos : X → ℝ) x = max (φ x) 0 from h3,
          show (ιL φ : X → ℝ) x = φ x from h4,
          show (h_lp : X → ℝ) x = max (-(g : X → ℝ) x) 0 from h5]
        have hnn : 0 ≤ max (-(g : X → ℝ) x) 0 := le_max_right _ _
        have hlip : |max (φ x) 0 - max (-(g : X → ℝ) x) 0| ≤
            |φ x - max (-(g : X → ℝ) x) 0| := by
          have hmx : max (max (-(g : X → ℝ) x) 0) 0 = max (-(g : X → ℝ) x) 0 :=
            max_eq_left hnn
          simpa only [hmx] using abs_max_sub_max_le_abs (φ x) (max (-(g : X → ℝ) x) 0) 0
        have hsq := sq_le_sq.mpr hlip
        simpa only [sq] using hsq
      have hinner_pos : 0 ≤ @inner ℝ _ _ g (ιL φpos) := by
        have heq : @inner ℝ _ _ g (ιL φpos) = ∫ x, (g : X → ℝ) x * φpos x ∂ν := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := ν) (𝕜 := ℝ) φpos] with x hx
          have hx' : (ιL φpos : X → ℝ) x = φpos x := hx
          change (ιL φpos : X → ℝ) x * (g : X → ℝ) x = (g : X → ℝ) x * φpos x
          rw [hx', mul_comm]
        rw [heq, ← hg_inner φpos]
        exact integral_nonneg fun x ↦ le_max_right (φ x) 0
      have hdiff : |@inner ℝ _ _ g (ιL φpos) - @inner ℝ _ _ g h_lp| ≤
          ‖g‖ * ‖ιL φpos - h_lp‖ := by
        rw [← inner_sub_right]
        exact abs_real_inner_le_norm g (ιL φpos - h_lp)
      have hlt2 : ‖g‖ * ‖ιL φpos - h_lp‖ < δ := by
        have hd' : ‖ιL φ - h_lp‖ < δ / (2 * (‖g‖ + 1)) := by
          rwa [dist_comm, dist_eq_norm] at hdist
        calc ‖g‖ * ‖ιL φpos - h_lp‖
            ≤ ‖g‖ * ‖ιL φ - h_lp‖ := mul_le_mul_of_nonneg_left hdist_pos (norm_nonneg _)
          _ ≤ ‖g‖ * (δ / (2 * (‖g‖ + 1))) :=
              mul_le_mul_of_nonneg_left hd'.le (norm_nonneg _)
          _ < (‖g‖ + 1) * (δ / (2 * (‖g‖ + 1))) := by
              nlinarith [show 0 < δ / (2 * (‖g‖ + 1)) by positivity]
          _ = δ / 2 := by field_simp
          _ < δ := half_lt_self hδ
      have habs := abs_sub_le_iff.mp hdiff
      linarith
    rw [L2.inner_def] at hinner_ge
    refine hinner_ge.trans_eq ?_
    refine integral_congr_ae ?_
    filter_upwards [hmem_neg.coeFn_toLp] with x hx
    change (h_lp : X → ℝ) x * (g : X → ℝ) x = max (-(g : X → ℝ) x) 0 * (g : X → ℝ) x
    rw [hx]
  have hneg_le : ∀ x, max (-(g : X → ℝ) x) 0 * (g : X → ℝ) x ≤ 0 := fun x ↦ by
    rcases le_or_gt 0 ((g : X → ℝ) x) with hx | hx
    · rw [max_eq_right (neg_nonpos.mpr hx), zero_mul]
    · rw [max_eq_left (neg_nonneg.mpr hx.le)]
      nlinarith
  have hint_prod : Integrable (fun x ↦ max (-(g : X → ℝ) x) 0 * (g : X → ℝ) x) ν :=
    (((Lp.memLp g).neg).sup (memLp_const 0)).integrable_mul (Lp.memLp g)
  have hzero : ∫ x, -(max (-(g : X → ℝ) x) 0 * (g : X → ℝ) x) ∂ν = 0 := by
    rw [integral_neg]
    have hle0 : ∫ x, max (-(g : X → ℝ) x) 0 * (g : X → ℝ) x ∂ν ≤ 0 :=
      integral_nonpos hneg_le
    linarith
  have hae0 := (integral_eq_zero_iff_of_nonneg
    (fun x ↦ neg_nonneg.mpr (hneg_le x)) hint_prod.neg).mp hzero
  filter_upwards [hae0] with x hx
  by_contra hlt
  push Not at hlt
  have hpos : 0 < -(g : X → ℝ) x := neg_pos.mpr hlt
  have hval : -(max (-(g : X → ℝ) x) 0 * (g : X → ℝ) x) = ((g : X → ℝ) x) ^ 2 := by
    rw [max_eq_left hpos.le]; ring
  rw [Pi.zero_apply, hval] at hx
  exact ne_of_lt hlt (sq_eq_zero_iff.mp hx)

/-- Legendre–Fenchel dual characterization of `sqDensityEnergy`: on any compact metric Borel space
with finite Borel measures `μ, ν`,
`sqDensityEnergy μ ν = ⨆ φ : C(X, ℝ), ENNReal.ofReal (2 * ∫ x, φ x ∂μ - ∫ x, (φ x) ^ 2 ∂ν)`. -/
theorem sqDensityEnergy_eq_iSup_continuousMap
    [MetricSpace X] [CompactSpace X] [BorelSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    sqDensityEnergy μ ν =
      ⨆ φ : C(X, ℝ), ENNReal.ofReal (2 * ∫ x, φ x ∂μ - ∫ x, (φ x) ^ 2 ∂ν) := by
  set S : ℝ≥0∞ := ⨆ φ : C(X, ℝ), ENNReal.ofReal (2 * ∫ x, φ x ∂μ - ∫ x, (φ x) ^ 2 ∂ν)
  refine le_antisymm ?_ (iSup_le (ofReal_dual_le_sqDensityEnergy μ ν))
  by_cases hS : S = ⊤
  · rw [hS]; exact le_top
  · set M : ℝ := S.toReal
    have hM_nonneg : 0 ≤ M := ENNReal.toReal_nonneg
    have hdual_le : ∀ φ : C(X, ℝ), 2 * ∫ x, φ x ∂μ - ∫ x, (φ x) ^ 2 ∂ν ≤ M := fun φ ↦ by
      have hle : ENNReal.ofReal (2 * ∫ x, φ x ∂μ - ∫ x, (φ x) ^ 2 ∂ν) ≤ S :=
        le_iSup (fun ψ : C(X, ℝ) ↦ ENNReal.ofReal (2 * ∫ x, ψ x ∂μ - ∫ x, (ψ x) ^ 2 ∂ν)) φ
      have hto := ENNReal.toReal_mono hS hle
      by_cases hpos : 0 ≤ 2 * ∫ x, φ x ∂μ - ∫ x, (φ x) ^ 2 ∂ν
      · rwa [ENNReal.toReal_ofReal hpos] at hto
      · linarith
    have hbound : ∀ φ : C(X, ℝ),
        |∫ x, φ x ∂μ| ≤ Real.sqrt M * ‖ContinuousMap.toLp 2 ν ℝ φ‖ := by
      intro φ
      have hnorm_sq : ‖ContinuousMap.toLp 2 ν ℝ φ‖ ^ 2 = ∫ x, (φ x) ^ 2 ∂ν := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := ν) (𝕜 := ℝ) φ] with x hx
        change (ContinuousMap.toLp 2 ν ℝ φ : X → ℝ) x *
          (ContinuousMap.toLp 2 ν ℝ φ : X → ℝ) x = (φ x) ^ 2
        rw [hx, sq]
      by_cases h0 : ‖ContinuousMap.toLp 2 ν ℝ φ‖ = 0
      · have hint_sq : ∫ x, (φ x) ^ 2 ∂ν = 0 := by rw [← hnorm_sq, h0]; norm_num
        have hI0 : ∫ x, φ x ∂μ = 0 := by
          by_contra hne
          let t : ℝ := (M + 1) / (∫ x, φ x ∂μ)
          have hst := hdual_le (t • φ)
          have h1 : ∫ x, (t • φ) x ∂μ = t * ∫ x, φ x ∂μ := by
            simp only [smul_apply, smul_eq_mul, integral_const_mul]
          have h2 : ∫ x, ((t • φ) x) ^ 2 ∂ν = t ^ 2 * ∫ x, (φ x) ^ 2 ∂ν := by
            have : (fun x ↦ ((t • φ) x) ^ 2) = fun x ↦ t ^ 2 * (φ x) ^ 2 := by
              ext x; simp [mul_pow]
            rw [this, integral_const_mul]
          rw [h1, h2, hint_sq, mul_zero, sub_zero] at hst
          have ht : t * ∫ x, φ x ∂μ = M + 1 := div_mul_cancel₀ (M + 1) hne
          rw [ht] at hst
          linarith
        rw [hI0, h0, abs_zero, mul_zero]
      · have hpos : 0 < ‖ContinuousMap.toLp 2 ν ℝ φ‖ :=
          lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        have hquad : ∀ t : ℝ,
            2 * t * (∫ x, φ x ∂μ) - t ^ 2 * ‖ContinuousMap.toLp 2 ν ℝ φ‖ ^ 2 ≤ M := fun t ↦ by
          have hst := hdual_le (t • φ)
          have h1 : ∫ x, (t • φ) x ∂μ = t * ∫ x, φ x ∂μ := by
            simp only [smul_apply, smul_eq_mul, integral_const_mul]
          have h2 : ∫ x, ((t • φ) x) ^ 2 ∂ν = t ^ 2 * ∫ x, (φ x) ^ 2 ∂ν := by
            have : (fun x ↦ ((t • φ) x) ^ 2) = fun x ↦ t ^ 2 * (φ x) ^ 2 := by
              ext x; simp [mul_pow]
            rw [this, integral_const_mul]
          rw [h1, h2, ← hnorm_sq] at hst
          linarith
        have hspec := hquad ((∫ x, φ x ∂μ) / ‖ContinuousMap.toLp 2 ν ℝ φ‖ ^ 2)
        have hnsq_pos : 0 < ‖ContinuousMap.toLp 2 ν ℝ φ‖ ^ 2 := sq_pos_of_pos hpos
        have hsq_le : (∫ x, φ x ∂μ) ^ 2 ≤ M * ‖ContinuousMap.toLp 2 ν ℝ φ‖ ^ 2 := by
          have hsimp : 2 * ((∫ x, φ x ∂μ) / ‖ContinuousMap.toLp 2 ν ℝ φ‖ ^ 2) * (∫ x, φ x ∂μ) -
              ((∫ x, φ x ∂μ) / ‖ContinuousMap.toLp 2 ν ℝ φ‖ ^ 2) ^ 2 *
                ‖ContinuousMap.toLp 2 ν ℝ φ‖ ^ 2 =
              (∫ x, φ x ∂μ) ^ 2 / ‖ContinuousMap.toLp 2 ν ℝ φ‖ ^ 2 := by
            field_simp; ring
          rw [hsimp] at hspec
          exact (div_le_iff₀ hnsq_pos).mp hspec
        have hsqrt := Real.sqrt_le_sqrt hsq_le
        rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul hM_nonneg,
          Real.sqrt_sq (norm_nonneg _)] at hsqrt
        exact hsqrt
    -- Extend the linear functional `φ ↦ ∫ φ ∂μ` from `C(X, ℝ)` along the dense map `toLp`
    let ιL : C(X, ℝ) →ₗ[ℝ] Lp ℝ 2 ν := (ContinuousMap.toLp 2 ν ℝ).toLinearMap
    let Iμ : C(X, ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun φ ↦ ∫ x, φ x ∂μ
        map_add' := fun φ₁ φ₂ ↦
          integral_add
            (φ₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (φ₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        map_smul' := fun c φ ↦ by
          simp only [smul_apply, smul_eq_mul, RingHom.id_apply, integral_const_mul] }
    have hdense : DenseRange ιL :=
      ContinuousMap.toLp_denseRange (α := X) (E := ℝ) (𝕜 := ℝ) (p := 2) (μ := ν) (by norm_num)
    have hnorm_I : ∀ φ : C(X, ℝ), ‖Iμ φ‖ ≤ Real.sqrt M * ‖ιL φ‖ := fun φ ↦ by
      have h := hbound φ
      rwa [← Real.norm_eq_abs] at h
    let L : Lp ℝ 2 ν →L[ℝ] ℝ := Iμ.extendOfNorm ιL
    have hL_apply : ∀ φ : C(X, ℝ), L (ιL φ) = ∫ x, φ x ∂μ := fun φ ↦
      LinearMap.extendOfNorm_eq hdense ⟨Real.sqrt M, hnorm_I⟩ φ
    have hL_norm : ‖L‖ ≤ Real.sqrt M :=
      ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg M)
        (LinearMap.norm_extendOfNorm_apply_le hdense (Real.sqrt M) hnorm_I)
    let g : Lp ℝ 2 ν := (InnerProductSpace.toDual ℝ (Lp ℝ 2 ν)).symm L
    have hg_norm : ‖g‖ ≤ Real.sqrt M := by simpa [g] using hL_norm
    have hg_inner : ∀ φ : C(X, ℝ), ∫ x, φ x ∂μ = ∫ x, (g : X → ℝ) x * φ x ∂ν := fun φ ↦ by
      rw [← hL_apply φ]
      have hdual : L (ιL φ) = @inner ℝ _ _ g (ιL φ) := by simp [g]
      rw [hdual, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := ν) (𝕜 := ℝ) φ] with x hx
      have hx' : (ιL φ : X → ℝ) x = φ x := hx
      change (ιL φ : X → ℝ) x * (g : X → ℝ) x = (g : X → ℝ) x * φ x
      rw [hx', mul_comm]
    have hg_nonneg : 0 ≤ᵐ[ν] (g : X → ℝ) := ae_nonneg_of_inner_continuousMap_nonneg g hg_inner
    -- Identify `μ = ν.withDensity (ENNReal.ofReal ∘ g)`
    let f_enn : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((g : X → ℝ) x)
    have hf_meas : AEMeasurable f_enn ν :=
      (Lp.aestronglyMeasurable g).aemeasurable.ennreal_ofReal
    have hf_lt : ∀ᵐ x ∂ν, f_enn x < ⊤ := Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
    have hf_int : Integrable (fun x ↦ (g : X → ℝ) x) ν :=
      (Lp.memLp g).integrable (by norm_num)
    have hfin_wd : IsFiniteMeasure (ν.withDensity f_enn) := by
      refine ⟨?_⟩
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      calc ∫⁻ x, ENNReal.ofReal ((g : X → ℝ) x) ∂ν
          ≤ ∫⁻ x, ‖(g : X → ℝ) x‖ₑ ∂ν :=
            lintegral_mono fun x ↦ by
              rw [Real.eNorm_eq_ofReal_abs]
              exact ENNReal.ofReal_le_ofReal (le_abs_self _)
        _ < ⊤ := hf_int.2
    have hμ_eq : μ = ν.withDensity f_enn := by
      refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ ↦ ?_
      have hφ_eq : ∫ x, φ x ∂μ = ∫ x, (g : X → ℝ) x * φ x ∂ν := hg_inner φ.toContinuousMap
      rw [hφ_eq, integral_withDensity_eq_integral_toReal_smul₀ hf_meas hf_lt]
      refine integral_congr_ae ?_
      filter_upwards [hg_nonneg] with x hx
      simp [f_enn, ENNReal.toReal_ofReal hx, smul_eq_mul]
    have hac : μ ≪ ν := hμ_eq ▸ withDensity_absolutelyContinuous ν f_enn
    have hrn_eq : μ.rnDeriv ν =ᵐ[ν] f_enn := by
      rw [hμ_eq]
      exact Measure.rnDeriv_withDensity₀ ν hf_meas
    rw [sqDensityEnergy_eq_lintegral hac]
    calc ∫⁻ x, (μ.rnDeriv ν x) ^ 2 ∂ν
        = ∫⁻ x, (f_enn x) ^ 2 ∂ν :=
          lintegral_congr_ae (hrn_eq.mono fun x hx ↦ congrArg (· ^ 2) hx)
      _ = ENNReal.ofReal (∫ x, ((g : X → ℝ) x) ^ 2 ∂ν) := by
          rw [ofReal_integral_eq_lintegral_ofReal (Lp.memLp g).integrable_sq
            (Eventually.of_forall fun _ ↦ sq_nonneg _)]
          refine lintegral_congr_ae ?_
          filter_upwards [hg_nonneg] with x hx
          simp [f_enn, ENNReal.ofReal_pow hx]
      _ = ENNReal.ofReal (‖g‖ ^ 2) := by
          congr 1
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae (Eventually.of_forall fun x ↦ by simp [sq])
      _ ≤ ENNReal.ofReal M := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc ‖g‖ ^ 2 ≤ (Real.sqrt M) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hg_norm 2
            _ = M := Real.sq_sqrt hM_nonneg
      _ = S := ENNReal.ofReal_toReal hS

end MeasureTheory.Measure

namespace MeasureTheory.FiniteMeasure

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Weak lower semicontinuity of the `L²` Radon–Nikodym density energy: on any compact metric
Borel space `(X, ν)`, the map `μ ↦ (μ : Measure X).sqDensityEnergy ν` is lower semicontinuous
with respect to the weak topology on `FiniteMeasure X`. -/
theorem lowerSemicontinuous_sqDensityEnergy (ν : Measure X) [IsFiniteMeasure ν] :
    LowerSemicontinuous (fun μ : FiniteMeasure X ↦ (μ : Measure X).sqDensityEnergy ν) := by
  have heq : (fun μ : FiniteMeasure X ↦ (μ : Measure X).sqDensityEnergy ν) =
      fun μ : FiniteMeasure X ↦ ⨆ φ : C(X, ℝ),
        ENNReal.ofReal (2 * ∫ x, φ x ∂(μ : Measure X) - ∫ x, (φ x) ^ 2 ∂ν) := by
    ext μ
    exact Measure.sqDensityEnergy_eq_iSup_continuousMap (μ : Measure X) ν
  rw [heq]
  refine lowerSemicontinuous_iSup fun φ ↦ ?_
  have hcont_int : Continuous (fun μ : FiniteMeasure X ↦ ∫ x, φ x ∂(μ : Measure X)) :=
    FiniteMeasure.continuous_integral_of_compactSpace φ
  exact (ENNReal.continuous_ofReal.comp
    ((continuous_const.mul hcont_int).sub continuous_const)).lowerSemicontinuous

end MeasureTheory.FiniteMeasure

end SqDensityEnergy


/-! ### Finite-partition conditional expectation (`partitionAvg`) in L² -/

section PartitionAveraging

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X]

/-- Cellwise averaging operator on a finite indexed family of sets `Q : ι → Set X`: on each cell
`Q i`, `partitionAvg ν Q u` takes the constant average `(ν (Q i)).toReal⁻¹ * ∫ x in Q i, u x ∂ν`
(using indicator summation so that for a pairwise-disjoint cover `⋃ i, Q i = univ` the value on
`Q i` is exact). -/
def partitionAvg {ι : Type*} [Fintype ι] (ν : Measure X) (Q : ι → Set X) (u : X → ℝ) (x : X) :
    ℝ :=
  ∑ i : ι, (Q i).indicator (fun _ ↦ ((ν (Q i)).toReal)⁻¹ * ∫ y in Q i, u y ∂ν) x

/-- Definitional formula for `MeasureTheory.partitionAvg`. -/
theorem partitionAvg_def {ι : Type*} [Fintype ι] (ν : Measure X) (Q : ι → Set X) (u : X → ℝ) :
    partitionAvg ν Q u =
      fun x ↦ ∑ i : ι, (Q i).indicator (fun _ ↦ ((ν (Q i)).toReal)⁻¹ * ∫ y in Q i, u y ∂ν) x :=
  rfl

/-- Evaluation of `partitionAvg` on a cell `Q i` of a pairwise disjoint family. -/
theorem partitionAvg_apply_of_mem {ι : Type*} [Fintype ι] (ν : Measure X) {Q : ι → Set X}
    (hdisj : Pairwise (Function.onFun Disjoint Q)) (u : X → ℝ) {i : ι} {x : X} (hx : x ∈ Q i) :
    partitionAvg ν Q u x = ((ν (Q i)).toReal)⁻¹ * ∫ y in Q i, u y ∂ν := by
  change (∑ j : ι, (Q j).indicator (fun _ ↦ ((ν (Q j)).toReal)⁻¹ * ∫ y in Q j, u y ∂ν) x) = _
  rw [Finset.sum_eq_single i]
  · simp [Set.indicator_of_mem hx]
  · intro j _ hji
    have hnot : x ∉ Q j := Set.disjoint_left.mp (hdisj hji.symm) hx
    simp [Set.indicator_of_notMem hnot]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- Linearity of `partitionAvg`:
`partitionAvg ν Q (u - v) x = partitionAvg ν Q u x - partitionAvg ν Q v x` for integrable
functions `u, v`. -/
theorem partitionAvg_sub {ι : Type*} [Fintype ι] {ν : Measure X} {Q : ι → Set X}
    {u v : X → ℝ} (hu : Integrable u ν) (hv : Integrable v ν) (x : X) :
    partitionAvg ν Q (u - v) x = partitionAvg ν Q u x - partitionAvg ν Q v x := by
  simp only [partitionAvg_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hx : x ∈ Q i
  · simp only [Set.indicator_of_mem hx, Pi.sub_apply]
    rw [integral_sub hu.integrableOn hv.integrableOn, mul_sub]
  · simp [Set.indicator_of_notMem hx]

/-- `partitionAvg ν Q u` is measurable when every cell `Q i` is measurable. -/
theorem measurable_partitionAvg {ι : Type*} [Fintype ι] (ν : Measure X) {Q : ι → Set X}
    (hmeas : ∀ i, MeasurableSet (Q i)) (u : X → ℝ) :
    Measurable (partitionAvg ν Q u) :=
  Finset.measurable_sum _ fun i _ ↦ measurable_const.indicator (hmeas i)

/-- `partitionAvg ν Q u` belongs to `L²(ν)` on any finite measure space when the cells are
measurable. -/
theorem memLp_partitionAvg {ι : Type*} [Fintype ι] {ν : Measure X} [IsFiniteMeasure ν]
    {Q : ι → Set X} (hmeas : ∀ i, MeasurableSet (Q i)) (u : X → ℝ) :
    MemLp (partitionAvg ν Q u) 2 ν := by
  classical
  have hsum : ∀ s : Finset ι,
      MemLp (fun x ↦ ∑ i ∈ s,
        (Q i).indicator (fun _ ↦ ((ν (Q i)).toReal)⁻¹ * ∫ y in Q i, u y ∂ν) x) 2 ν := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact ((memLp_const _).indicator (hmeas a).nullMeasurableSet).add ih
  exact hsum Finset.univ

/-- Pythagorean orthogonality in `L²(ν)` for `partitionAvg`: for `u ∈ L²(ν)` and any finite
measurable partition `Q : ι → Set X` covering `univ`,
`∫ u² = ∫ (partitionAvg ν Q u)² + ∫ (u - partitionAvg ν Q u)²`. -/
theorem integral_sq_eq_integral_sq_partitionAvg_add {ι : Type*} [Fintype ι]
    {ν : Measure X} [IsFiniteMeasure ν] {Q : ι → Set X}
    (hmeas : ∀ i, MeasurableSet (Q i))
    (hdisj : Pairwise (Function.onFun Disjoint Q))
    (hcov : ⋃ i, Q i = univ)
    {u : X → ℝ} (hu : MemLp u 2 ν) :
    ∫ x, (u x) ^ 2 ∂ν =
      ∫ x, (partitionAvg ν Q u x) ^ 2 ∂ν +
        ∫ x, (u x - partitionAvg ν Q u x) ^ 2 ∂ν := by
  set p := partitionAvg ν Q u
  have hp : MemLp p 2 ν := memLp_partitionAvg hmeas u
  have hdiff : MemLp (fun x ↦ u x - p x) 2 ν := hu.sub hp
  have hcross_int : Integrable (fun x ↦ p x * (u x - p x)) ν := hp.integrable_mul hdiff
  have hcross_zero : ∫ x, p x * (u x - p x) ∂ν = 0 := by
    rw [← setIntegral_univ, ← hcov,
      integral_iUnion_fintype hmeas hdisj (fun _ ↦ hcross_int.integrableOn)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    set c : ℝ := ((ν (Q i)).toReal)⁻¹ * ∫ y in Q i, u y ∂ν
    have heq_on : Set.EqOn (fun x ↦ p x * (u x - p x)) (fun x ↦ c * (u x - c)) (Q i) := by
      intro x hx
      dsimp only
      have hpx : p x = c := partitionAvg_apply_of_mem ν hdisj u hx
      rw [hpx]
    rw [setIntegral_congr_fun (hmeas i) heq_on, integral_const_mul,
      integral_sub (hu.integrable (by norm_num)).integrableOn
        (integrableOn_const (measure_ne_top _ _))]
    by_cases h0 : ν (Q i) = 0
    · simp [c, h0]
    · have hpos : (ν (Q i)).toReal ≠ 0 := (ENNReal.toReal_pos h0 (measure_ne_top _ _)).ne'
      simp only [setIntegral_const, smul_eq_mul, Measure.real]
      have hmul : (ν (Q i)).toReal * c = ∫ y in Q i, u y ∂ν := by
        simp only [c]
        field_simp
      rw [hmul, sub_self, mul_zero]
  have hexp : ∫ x, (u x) ^ 2 ∂ν =
      ∫ x, ((p x) ^ 2 + (u x - p x) ^ 2 + 2 * (p x * (u x - p x))) ∂ν := by
    congr 1; ext x; ring
  have h1 : Integrable (fun x ↦ (p x) ^ 2) ν := hp.integrable_sq
  have h2 : Integrable (fun x ↦ (u x - p x) ^ 2) ν := hdiff.integrable_sq
  have hadd1 : ∫ x, ((p x) ^ 2 + (u x - p x) ^ 2 + 2 * (p x * (u x - p x))) ∂ν =
      ∫ x, ((p x) ^ 2 + (u x - p x) ^ 2) ∂ν + ∫ x, 2 * (p x * (u x - p x)) ∂ν :=
    integral_add (f := fun x ↦ (p x) ^ 2 + (u x - p x) ^ 2)
      (g := fun x ↦ 2 * (p x * (u x - p x))) (h1.add h2) (hcross_int.const_mul 2)
  have hadd2 : ∫ x, ((p x) ^ 2 + (u x - p x) ^ 2) ∂ν =
      ∫ x, (p x) ^ 2 ∂ν + ∫ x, (u x - p x) ^ 2 ∂ν :=
    integral_add h1 h2
  rw [hexp, hadd1, hadd2, integral_const_mul, hcross_zero, mul_zero, add_zero]

/-- `L²`-contraction of the finite-partition averaging operator:
`∫ x, (partitionAvg ν Q u x) ^ 2 ∂ν ≤ ∫ x, (u x) ^ 2 ∂ν`. -/
theorem integral_sq_partitionAvg_le {ι : Type*} [Fintype ι]
    {ν : Measure X} [IsFiniteMeasure ν] {Q : ι → Set X}
    (hmeas : ∀ i, MeasurableSet (Q i))
    (hdisj : Pairwise (Function.onFun Disjoint Q))
    (hcov : ⋃ i, Q i = univ)
    {u : X → ℝ} (hu : MemLp u 2 ν) :
    ∫ x, (partitionAvg ν Q u x) ^ 2 ∂ν ≤ ∫ x, (u x) ^ 2 ∂ν := by
  rw [integral_sq_eq_integral_sq_partitionAvg_add hmeas hdisj hcov hu]
  linarith [integral_nonneg (μ := ν) fun x ↦ sq_nonneg (u x - partitionAvg ν Q u x)]

/-- Pointwise oscillation bound for `partitionAvg`: if `x ∈ Q i` for a measurable cell `Q i` with
`ν (Q i) ≠ 0`, and `|v y - v x| ≤ ε` for all `y ∈ Q i`, then `|partitionAvg ν Q v x - v x| ≤ ε`. -/
theorem abs_partitionAvg_sub_le_of_osc {ι : Type*} [Fintype ι]
    {ν : Measure X} [IsFiniteMeasure ν] {Q : ι → Set X}
    (hmeas : ∀ i, MeasurableSet (Q i))
    (hdisj : Pairwise (Function.onFun Disjoint Q))
    {v : X → ℝ} (hv : Integrable v ν) {i : ι} {x : X} (hx : x ∈ Q i)
    (hpos : ν (Q i) ≠ 0) {ε : ℝ}
    (hosc : ∀ y ∈ Q i, |v y - v x| ≤ ε) :
    |partitionAvg ν Q v x - v x| ≤ ε := by
  have hm_pos : 0 < (ν (Q i)).toReal := ENNReal.toReal_pos hpos (measure_ne_top _ _)
  rw [partitionAvg_apply_of_mem ν hdisj v hx]
  have hsub : ((ν (Q i)).toReal)⁻¹ * ∫ y in Q i, v y ∂ν - v x =
      ((ν (Q i)).toReal)⁻¹ * ∫ y in Q i, (v y - v x) ∂ν := by
    rw [integral_sub hv.integrableOn (integrableOn_const (measure_ne_top _ _)),
      setIntegral_const, smul_eq_mul, Measure.real, mul_sub]
    field_simp
  rw [hsub, abs_mul, abs_of_pos (inv_pos.mpr hm_pos)]
  have hmono : ∫ y in Q i, |v y - v x| ∂ν ≤ ∫ _y in Q i, ε ∂ν :=
    setIntegral_mono_on (f := fun y ↦ |v y - v x|) (g := fun _ ↦ ε)
      ((hv.sub (integrable_const (v x))).integrableOn.abs)
      (integrableOn_const (measure_ne_top _ _)) (hmeas i) hosc
  calc ((ν (Q i)).toReal)⁻¹ * |∫ y in Q i, (v y - v x) ∂ν|
      ≤ ((ν (Q i)).toReal)⁻¹ * ∫ y in Q i, |v y - v x| ∂ν := by
        gcongr; exact abs_integral_le_integral_abs
    _ ≤ ((ν (Q i)).toReal)⁻¹ * ∫ _y in Q i, ε ∂ν := by gcongr
    _ = ε := by
        rw [setIntegral_const, smul_eq_mul, Measure.real]
        field_simp

/-- `L²`-convergence of finite-partition cellwise averages on a compact metric Borel space:
for any `u ∈ L²(ν)` and any `ε > 0`, there exists `δ > 0` such that for *every* finite measurable
partition `Q : ι → Set X` with `Metric.diam (Q i) < δ` for all `i`,
`∫ x, (partitionAvg ν Q u x - u x) ^ 2 ∂ν < ε`. -/
theorem exists_delta_integral_sq_partitionAvg_sub_lt
    [MetricSpace X] [CompactSpace X] [BorelSpace X]
    {ν : Measure X} [IsFiniteMeasure ν] {u : X → ℝ} (hu : MemLp u 2 ν)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {ι : Type*} [Fintype ι] (Q : ι → Set X),
      (∀ i, MeasurableSet (Q i)) → Pairwise (Function.onFun Disjoint Q) → (⋃ i, Q i = univ) →
      (∀ i, Metric.diam (Q i) < δ) →
      ∫ x, (partitionAvg ν Q u x - u x) ^ 2 ∂ν < ε := by
  have hdense : DenseRange (ContinuousMap.toLp 2 ν ℝ : C(X, ℝ) →L[ℝ] Lp ℝ 2 ν) :=
    ContinuousMap.toLp_denseRange (α := X) (E := ℝ) (𝕜 := ℝ) (p := 2) (μ := ν) (by norm_num)
  have hη : 0 < Real.sqrt ε / 4 := by positivity
  obtain ⟨_, ⟨v, rfl⟩, hv_dist⟩ :=
    Metric.mem_closure_iff.mp (hdense (hu.toLp u)) (Real.sqrt ε / 4) hη
  have hv_mem : MemLp (fun x ↦ v x) 2 ν :=
    v.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have huv_sq : ∫ x, (u x - v x) ^ 2 ∂ν < ε / 16 := by
    have hnorm : ‖hu.toLp u - ContinuousMap.toLp 2 ν ℝ v‖ < Real.sqrt ε / 4 := by
      rwa [dist_eq_norm] at hv_dist
    have hsq : ‖hu.toLp u - ContinuousMap.toLp 2 ν ℝ v‖ ^ 2 < (Real.sqrt ε / 4) ^ 2 :=
      pow_lt_pow_left₀ hnorm (norm_nonneg _) (by norm_num)
    have hnsq : ‖hu.toLp u - ContinuousMap.toLp 2 ν ℝ v‖ ^ 2 = ∫ x, (u x - v x) ^ 2 ∂ν := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (hu.toLp u) (ContinuousMap.toLp 2 ν ℝ v),
        hu.coeFn_toLp, ContinuousMap.coeFn_toLp (p := 2) (μ := ν) (𝕜 := ℝ) v] with x h1 h2 h3
      simp only [RCLike.inner_apply, conj_trivial]
      rw [h1, Pi.sub_apply, h2, h3, sq]
    rw [hnsq, div_pow, Real.sq_sqrt hε.le] at hsq
    linarith
  have huc : UniformContinuous v := CompactSpace.uniformContinuous_of_continuous v.continuous
  set γ : ℝ := Real.sqrt (ε / (6 * ((ν univ).toReal + 1)))
  have hγ : 0 < γ := by positivity
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.uniformContinuous_iff.mp huc γ hγ
  refine ⟨δ, hδ, fun {ι} _ Q hmeas hdisj hcov hdiam ↦ ?_⟩
  have hu_int : Integrable u ν := hu.integrable (by norm_num)
  have hv_int : Integrable (fun x ↦ v x) ν := hv_mem.integrable (by norm_num)
  have hpu : MemLp (partitionAvg ν Q u) 2 ν := memLp_partitionAvg hmeas u
  have hpv : MemLp (partitionAvg ν Q (fun x ↦ v x)) 2 ν := memLp_partitionAvg hmeas _
  have hdiff_p : ∫ x, (partitionAvg ν Q u x - partitionAvg ν Q (fun y ↦ v y) x) ^ 2 ∂ν ≤
      ∫ x, (u x - v x) ^ 2 ∂ν := by
    have heq : ∫ x, (partitionAvg ν Q u x - partitionAvg ν Q (fun y ↦ v y) x) ^ 2 ∂ν =
        ∫ x, (partitionAvg ν Q (u - fun y ↦ v y) x) ^ 2 ∂ν := by
      congr 1; ext x; rw [partitionAvg_sub hu_int hv_int x]
    rw [heq]
    exact integral_sq_partitionAvg_le hmeas hdisj hcov (hu.sub hv_mem)
  have hpv_sub : ∫ x, (partitionAvg ν Q (fun y ↦ v y) x - v x) ^ 2 ∂ν ≤
      (ν univ).toReal * γ ^ 2 := by
    have hsum_mass : ∑ i : ι, (ν (Q i)).toReal = (ν univ).toReal := by
      rw [← hcov, measure_iUnion hdisj hmeas, tsum_fintype,
        ENNReal.toReal_sum (fun i _ ↦ measure_ne_top _ _)]
    have hsplit_int : ∫ x, (partitionAvg ν Q (fun y ↦ v y) x - v x) ^ 2 ∂ν =
        ∑ i : ι, ∫ x in Q i, (partitionAvg ν Q (fun y ↦ v y) x - v x) ^ 2 ∂ν := by
      rw [← setIntegral_univ, ← hcov]
      exact integral_iUnion_fintype (f := fun x ↦ (partitionAvg ν Q (fun y ↦ v y) x - v x) ^ 2)
        hmeas hdisj (fun _ ↦ ((hpv.sub hv_mem).integrable_sq).integrableOn)
    rw [hsplit_int, ← hsum_mass, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases h0 : ν (Q i) = 0
    · simp [h0]
    · calc ∫ x in Q i, (partitionAvg ν Q (fun y ↦ v y) x - v x) ^ 2 ∂ν
          ≤ ∫ _x in Q i, γ ^ 2 ∂ν := by
            refine setIntegral_mono_on ((hpv.sub hv_mem).integrable_sq).integrableOn
              (integrableOn_const (measure_ne_top _ _)) (hmeas i) fun x hx ↦ ?_
            have hosc : ∀ y ∈ Q i, |v y - v x| ≤ γ := fun y hy ↦ by
              rw [← Real.dist_eq]
              refine (hδ_spec ?_).le
              exact (Metric.dist_le_diam_of_mem
                (Metric.isBounded_of_compactSpace.subset (subset_univ _)) hy hx).trans_lt (hdiam i)
            have habs := abs_partitionAvg_sub_le_of_osc hmeas hdisj hv_int hx h0 hosc
            exact sq_le_sq.mpr (by simpa [abs_of_pos hγ] using habs)
        _ = (ν (Q i)).toReal * γ ^ 2 := by
            rw [setIntegral_const, smul_eq_mul, Measure.real]
  have hpoint : ∀ x, (partitionAvg ν Q u x - u x) ^ 2 ≤
      3 * ((partitionAvg ν Q u x - partitionAvg ν Q (fun y ↦ v y) x) ^ 2 +
           (partitionAvg ν Q (fun y ↦ v y) x - v x) ^ 2 +
           (u x - v x) ^ 2) := fun x ↦ by
    set a := partitionAvg ν Q u x - partitionAvg ν Q (fun y ↦ v y) x
    set b := partitionAvg ν Q (fun y ↦ v y) x - v x
    set c := v x - u x
    have hsum : partitionAvg ν Q u x - u x = a + b + c := by simp [a, b, c]
    have hc : c ^ 2 = (u x - v x) ^ 2 := by simp [c]; ring
    rw [hsum, ← hc]
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have h1 : Integrable (fun x ↦ (partitionAvg ν Q u x - partitionAvg ν Q (fun y ↦ v y) x) ^ 2) ν :=
    (hpu.sub hpv).integrable_sq
  have h2 : Integrable (fun x ↦ (partitionAvg ν Q (fun y ↦ v y) x - v x) ^ 2) ν :=
    (hpv.sub hv_mem).integrable_sq
  have h3 : Integrable (fun x ↦ (u x - v x) ^ 2) ν := (hu.sub hv_mem).integrable_sq
  have hsplit : ∫ x, ((partitionAvg ν Q u x - partitionAvg ν Q (fun y ↦ v y) x) ^ 2 +
        (partitionAvg ν Q (fun y ↦ v y) x - v x) ^ 2 + (u x - v x) ^ 2) ∂ν =
      ∫ x, (partitionAvg ν Q u x - partitionAvg ν Q (fun y ↦ v y) x) ^ 2 ∂ν +
        ∫ x, (partitionAvg ν Q (fun y ↦ v y) x - v x) ^ 2 ∂ν +
        ∫ x, (u x - v x) ^ 2 ∂ν := by
    rw [integral_add (f := fun x ↦
          (partitionAvg ν Q u x - partitionAvg ν Q (fun y ↦ v y) x) ^ 2 +
          (partitionAvg ν Q (fun y ↦ v y) x - v x) ^ 2)
        (g := fun x ↦ (u x - v x) ^ 2) (h1.add h2) h3, integral_add h1 h2]
  calc ∫ x, (partitionAvg ν Q u x - u x) ^ 2 ∂ν
      ≤ ∫ x, 3 * ((partitionAvg ν Q u x - partitionAvg ν Q (fun y ↦ v y) x) ^ 2 +
          (partitionAvg ν Q (fun y ↦ v y) x - v x) ^ 2 + (u x - v x) ^ 2) ∂ν :=
        integral_mono (hpu.sub hu).integrable_sq (((h1.add h2).add h3).const_mul 3) hpoint
    _ = 3 * (∫ x, (partitionAvg ν Q u x - partitionAvg ν Q (fun y ↦ v y) x) ^ 2 ∂ν +
          ∫ x, (partitionAvg ν Q (fun y ↦ v y) x - v x) ^ 2 ∂ν +
          ∫ x, (u x - v x) ^ 2 ∂ν) := by
        rw [integral_const_mul, hsplit]
    _ ≤ 3 * (∫ x, (u x - v x) ^ 2 ∂ν + (ν univ).toReal * γ ^ 2 + ∫ x, (u x - v x) ^ 2 ∂ν) := by
        linarith [hdiff_p, hpv_sub]
    _ < 3 * (ε / 16 + ε / 6 + ε / 16) := by
        have hγ_sq : (ν univ).toReal * γ ^ 2 < ε / 6 := by
          rw [Real.sq_sqrt (by positivity)]
          have hle : (ν univ).toReal < (ν univ).toReal + 1 := lt_add_one _
          calc (ν univ).toReal * (ε / (6 * ((ν univ).toReal + 1)))
              < ((ν univ).toReal + 1) * (ε / (6 * ((ν univ).toReal + 1))) := by
                nlinarith [show 0 < ε / (6 * ((ν univ).toReal + 1)) by positivity]
            _ = ε / 6 := by field_simp
        linarith [huv_sq, hγ_sq]
    _ < ε := by linarith

end MeasureTheory

end PartitionAveraging

/-! ### Non-vacuity witnesses -/

section Witnesses

/-- Positive and negative witnesses for `Measure.sqDensityEnergy` on any nontrivial measurable
space with a measurable singleton: `sqDensityEnergy (dirac x) (dirac x) = 1 < ⊤` whereas
`sqDensityEnergy (dirac y) (dirac x) = ⊤` for `y ≠ x`. -/
theorem MeasureTheory.exists_sqDensityEnergy_lt_top_and_eq_top
    {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Nontrivial X] :
    ∃ (μ₁ μ₂ ν : Measure X),
      IsFiniteMeasure μ₁ ∧ IsFiniteMeasure μ₂ ∧ IsFiniteMeasure ν ∧
      μ₁.sqDensityEnergy ν < ⊤ ∧ μ₂.sqDensityEnergy ν = ⊤ := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  refine ⟨Measure.dirac x, Measure.dirac y, Measure.dirac x, inferInstance, inferInstance,
    inferInstance, ?_, ?_⟩
  · rw [Measure.sqDensityEnergy_self]
    simp
  · refine Measure.sqDensityEnergy_of_not_ac fun hac ↦ ?_
    have h0 : Measure.dirac x {y} = 0 := by
      rw [Measure.dirac_apply' _ (measurableSet_singleton y)]
      simp [hxy]
    have h1 := hac h0
    simp at h1

end Witnesses
