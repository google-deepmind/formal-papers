/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Moments.SphericalKhinchin.RadialDerivative

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Shifted Spherical Moments: Convexity, Concavity, and Monotonicity

This module defines the regularized and exact shifted spherical moments `shiftedSphereRegMoment`
and `shiftedSphereMoment`, proves their continuity and regularization limit as $\delta \to 0^+$,
and establishes convexity ($p \ge 2$, $d \ge 2$), concavity ($1 \le q \le 2$, $d \ge 3$),
bimonotonicity in norm and radius ($q \ge 0$, $d \ge 2$), and the polar factorization of the
uniform ball measure.

## Main declarations

* `ProbabilityTheory.shiftedSphereRegMoment`, `ProbabilityTheory.shiftedSphereMoment`:
  regularized and exact shifted spherical moments with unfolding and boundary-value lemmas.
* `ProbabilityTheory.tendsto_shiftedSphereRegMoment_nhdsGT_zero`: $\delta \to 0^+$ limit.
* `ProbabilityTheory.convexOn_shiftedSphereRegMoment`,
  `ProbabilityTheory.convexOn_shiftedSphereMoment`: convexity on $[0, \infty)$ for $p \ge 2$.
* `ProbabilityTheory.concaveOn_shiftedSphereRegMoment`,
  `ProbabilityTheory.concaveOn_shiftedSphereMoment`: concavity on $[0, \infty)$ for
  $1 \le q \le 2$.
* `ProbabilityTheory.monotoneOn_shiftedSphereMoment`,
  `ProbabilityTheory.norm_rpow_le_shiftedSphereMoment`,
  `ProbabilityTheory.rpow_half_le_shiftedSphereMoment`,
  `ProbabilityTheory.max_le_shiftedSphereMoment`,
  `ProbabilityTheory.shiftedSphereMoment_le_shiftedSphereMoment_of_norm_le`: monotonicity in
  radius and norm.
* `ProbabilityTheory.map_smul_prod_uniformSphereMeasure_betaMeasure`,
  `ProbabilityTheory.norm_rpow_le_integral_uniformBallMeasure`: polar factorization and lower
  moment bound for `uniformBallMeasure`.

## References

* Jacek Jakimiuk, Colin Tang, Tomasz Tkocz, *Khinchin inequalities for uniforms on spheres with
  a deficit*, arXiv:2506.22040 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module ProbabilityTheory Set
open TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

section ShiftedMoments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The **shifted regularized spherical moment**
$g_{v,p,\delta}(t) =
\int_{S(E)} (\|v + \sqrt{t}\,u\|^2 + \delta)^{p/2}\,\mathrm{d}\mu_{S(E)}(u)$. -/
def shiftedSphereRegMoment (v : E) (p δ t : ℝ) : ℝ :=
  ∫ u : sphere (0 : E) 1, (‖v + Real.sqrt t • (u : E)‖ ^ 2 + δ) ^ (p / 2)
    ∂uniformSphereMeasure E

/-- Unfolding formula for `shiftedSphereRegMoment`. -/
theorem shiftedSphereRegMoment_def (v : E) (p δ t : ℝ) :
    shiftedSphereRegMoment v p δ t =
      ∫ u : sphere (0 : E) 1, (‖v + Real.sqrt t • (u : E)‖ ^ 2 + δ) ^ (p / 2)
        ∂uniformSphereMeasure E := by
  rw [shiftedSphereRegMoment]

/-- Expression of `shiftedSphereRegMoment` in terms of `regRadialPow`. -/
theorem shiftedSphereRegMoment_eq_integral_regRadialPow (v : E) (p δ t : ℝ) :
    shiftedSphereRegMoment v p δ t =
      ∫ u : sphere (0 : E) 1, regRadialPow p δ (v + Real.sqrt t • (u : E))
        ∂uniformSphereMeasure E := by
  simp_rw [shiftedSphereRegMoment_def, regRadialPow_def]

/-- The **shifted spherical moment**
$g_{v,p}(t) = \int_{S(E)} \|v + \sqrt{t}\,u\|^p\,\mathrm{d}\mu_{S(E)}(u)$. -/
def shiftedSphereMoment (v : E) (p t : ℝ) : ℝ :=
  ∫ u : sphere (0 : E) 1, ‖v + Real.sqrt t • (u : E)‖ ^ p ∂uniformSphereMeasure E

/-- Unfolding formula for `shiftedSphereMoment`. -/
theorem shiftedSphereMoment_def (v : E) (p t : ℝ) :
    shiftedSphereMoment v p t =
      ∫ u : sphere (0 : E) 1, ‖v + Real.sqrt t • (u : E)‖ ^ p ∂uniformSphereMeasure E := by
  rw [shiftedSphereMoment]

/-- At `δ = 0`, `shiftedSphereRegMoment` reduces to `shiftedSphereMoment`. -/
@[simp, grind =]
theorem shiftedSphereRegMoment_zero_delta (v : E) (p t : ℝ) :
    shiftedSphereRegMoment v p 0 t = shiftedSphereMoment v p t := by
  simp_rw [shiftedSphereRegMoment_eq_integral_regRadialPow, regRadialPow_zero_delta,
    shiftedSphereMoment_def]

/-- At `t = 0` in positive dimension,
`shiftedSphereRegMoment v p δ 0 = (‖v‖ ^ 2 + δ) ^ (p / 2)`. -/
@[simp]
theorem shiftedSphereRegMoment_zero [Nontrivial E] (v : E) (p δ : ℝ) :
    shiftedSphereRegMoment v p δ 0 = (‖v‖ ^ 2 + δ) ^ (p / 2) := by
  simp [shiftedSphereRegMoment_def]

/-- At `t = 0` in positive dimension, `shiftedSphereMoment v p 0 = ‖v‖ ^ p`. -/
@[simp]
theorem shiftedSphereMoment_zero [Nontrivial E] (v : E) (p : ℝ) :
    shiftedSphereMoment v p 0 = ‖v‖ ^ p := by
  simp [shiftedSphereMoment_def]

/-- For $\delta > 0$, `shiftedSphereRegMoment v p δ` is continuous on $\mathbb{R}$. -/
theorem continuous_shiftedSphereRegMoment (v : E) (p : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Continuous (shiftedSphereRegMoment v p δ) := by
  have hcont : Continuous (fun (t : ℝ) (u : sphere (0 : E) 1) ↦
      regRadialPow p δ (v + Real.sqrt t • (u : E))).uncurry :=
    (contDiff_regRadialPow p hδ (n := 0)).continuous.comp
      (continuous_const.add ((Real.continuous_sqrt.comp continuous_fst).smul
        (continuous_subtypeVal.comp continuous_snd)))
  have heq : shiftedSphereRegMoment v p δ =
      fun t ↦ ∫ u in Set.univ, regRadialPow p δ (v + Real.sqrt t • (u : E))
        ∂uniformSphereMeasure E := by
    ext t
    rw [shiftedSphereRegMoment_eq_integral_regRadialPow, setIntegral_univ]
  rw [heq]
  exact continuous_parametric_integral_of_continuous (μ := uniformSphereMeasure E) hcont
    isCompact_univ

/-- For $\delta > 0$, `shiftedSphereRegMoment v p δ` is continuous on $[0, \infty)$. -/
theorem continuousOn_shiftedSphereRegMoment (v : E) (p : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ContinuousOn (shiftedSphereRegMoment v p δ) (Ici 0) :=
  (continuous_shiftedSphereRegMoment v p hδ).continuousOn

/-- For $p \ge 0$, `shiftedSphereMoment v p` is continuous on $\mathbb{R}$. -/
theorem continuous_shiftedSphereMoment (v : E) {p : ℝ} (hp : 0 ≤ p) :
    Continuous (shiftedSphereMoment v p) := by
  have hrpow : Continuous fun x : E ↦ ‖x‖ ^ p :=
    continuous_norm.rpow_const fun _ ↦ Or.inr hp
  have hcont : Continuous (fun (t : ℝ) (u : sphere (0 : E) 1) ↦
      ‖v + Real.sqrt t • (u : E)‖ ^ p).uncurry :=
    hrpow.comp (continuous_const.add ((Real.continuous_sqrt.comp continuous_fst).smul
      (continuous_subtypeVal.comp continuous_snd)))
  have heq : shiftedSphereMoment v p =
      fun t ↦ ∫ u in Set.univ, ‖v + Real.sqrt t • (u : E)‖ ^ p ∂uniformSphereMeasure E := by
    ext t
    rw [shiftedSphereMoment_def, setIntegral_univ]
  rw [heq]
  exact continuous_parametric_integral_of_continuous (μ := uniformSphereMeasure E) hcont
    isCompact_univ

/-- For $p \ge 0$, `shiftedSphereMoment v p` is continuous on $[0, \infty)$. -/
theorem continuousOn_shiftedSphereMoment (v : E) {p : ℝ} (hp : 0 ≤ p) :
    ContinuousOn (shiftedSphereMoment v p) (Ici 0) :=
  (continuous_shiftedSphereMoment v hp).continuousOn

/-- Pointwise convergence of `shiftedSphereRegMoment v p δ t` to `shiftedSphereMoment v p t` as
$\delta \to 0^+$ for $p \ge 0$. -/
theorem tendsto_shiftedSphereRegMoment_nhdsGT_zero (v : E) {p : ℝ} (hp : 0 ≤ p) (t : ℝ) :
    Tendsto (fun δ ↦ shiftedSphereRegMoment v p δ t) (𝓝[>] 0)
      (𝓝 (shiftedSphereMoment v p t)) := by
  set B := ((‖v‖ + Real.sqrt t) ^ 2 + 1) ^ (p / 2)
  have hhp : 0 ≤ p / 2 := by positivity
  have hlim : Tendsto (fun δ ↦ ∫ u : sphere (0 : E) 1,
        (‖v + Real.sqrt t • (u : E)‖ ^ 2 + δ) ^ (p / 2) ∂uniformSphereMeasure E)
      (𝓝[>] 0)
      (𝓝 (∫ u : sphere (0 : E) 1,
        (‖v + Real.sqrt t • (u : E)‖ ^ 2 + 0) ^ (p / 2) ∂uniformSphereMeasure E)) := by
    refine tendsto_integral_filter_of_dominated_convergence (bound := fun _ ↦ B)
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun δ _ ↦
        (((continuous_norm.pow 2).comp
          (continuous_const.add (continuous_const.smul continuous_subtypeVal))
          |>.add continuous_const).rpow_const fun _ ↦ Or.inr hhp).aestronglyMeasurable)
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun δ hδ ↦
        ae_of_all _ fun u ↦ by
          have hnonneg : 0 ≤ ‖v + Real.sqrt t • (u : E)‖ ^ 2 + δ :=
            add_nonneg (sq_nonneg _) hδ.1.le
          rw [Real.norm_of_nonneg (Real.rpow_nonneg hnonneg _)]
          refine Real.rpow_le_rpow hnonneg ?_ hhp
          have htri : ‖v + Real.sqrt t • (u : E)‖ ≤ ‖v‖ + Real.sqrt t := by
            calc ‖v + Real.sqrt t • (u : E)‖
                ≤ ‖v‖ + ‖Real.sqrt t • (u : E)‖ := norm_add_le _ _
              _ = ‖v‖ + Real.sqrt t := by
                  rw [norm_smul, norm_eq_of_mem_sphere u, mul_one,
                    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          have hsq : ‖v + Real.sqrt t • (u : E)‖ ^ 2 ≤ (‖v‖ + Real.sqrt t) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
          linarith [hδ.2])
      (integrable_const B)
      (ae_of_all _ fun u ↦
        ((continuousAt_const.add continuousAt_id).rpow_const (Or.inr hhp)).tendsto.mono_left
          nhdsWithin_le_nhds)
  simpa only [← shiftedSphereRegMoment_def, shiftedSphereRegMoment_zero_delta] using hlim

/-- **Convexity of `shiftedSphereRegMoment` for $p \ge 2$, $d \ge 2$, $\delta > 0$.** -/
theorem convexOn_shiftedSphereRegMoment (hd : 2 ≤ finrank ℝ E) (v : E) {p δ : ℝ}
    (hp2 : 2 ≤ p) (hδ : 0 < δ) :
    ConvexOn ℝ (Ici 0) (shiftedSphereRegMoment v p δ) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hΨ4 : ContDiff ℝ 4 (regRadialPow p δ : E → ℝ) := contDiff_regRadialPow p hδ
  have hΨ2 : ContDiff ℝ 2 (regRadialPow p δ : E → ℝ) := contDiff_regRadialPow p hδ
  set g := shiftedSphereRegMoment v p δ
  have hg_eq : g = fun w ↦
      ∫ u : sphere (0 : E) 1, regRadialPow p δ (v + Real.sqrt w • (u : E))
        ∂uniformSphereMeasure E :=
    funext (shiftedSphereRegMoment_eq_integral_regRadialPow v p δ)
  refine convexOn_of_deriv2_nonneg (convex_Ici 0) (continuousOn_shiftedSphereRegMoment v p hδ)
    (fun t ht ↦ ?_) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · rw [interior_Ici] at ht
    rw [hg_eq]
    exact (hasDerivAt_integral_uniformSphereMeasure_shift_sqrt hΨ2 v ht).differentiableAt
      |>.differentiableWithinAt
  · rw [interior_Ici] at ht
    rw [hg_eq]
    exact (hasDerivAt_deriv_integral_uniformSphereMeasure_shift_sqrt hΨ4 v ht).differentiableAt
      |>.differentiableWithinAt
  · rw [interior_Ici] at ht
    rw [← iteratedDeriv_eq_iterate, hg_eq,
      iteratedDeriv_two_integral_uniformSphereMeasure_shift_sqrt hΨ4 v ht]
    refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioo fun r hr ↦ ?_)
    refine mul_nonneg (pow_nonneg hr.1.le _) (integral_nonneg fun x ↦ ?_)
    exact biharmonic_regRadialPow_nonneg hd hp2 hδ _

/-- **Concavity of `shiftedSphereRegMoment` for $1 \le q \le 2$, $d \ge 3$, $\delta > 0$.** -/
theorem concaveOn_shiftedSphereRegMoment (hd : 3 ≤ finrank ℝ E) (v : E) {q δ : ℝ}
    (hq1 : 1 ≤ q) (hq2 : q ≤ 2) (hδ : 0 < δ) :
    ConcaveOn ℝ (Ici 0) (shiftedSphereRegMoment v q δ) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hΨ4 : ContDiff ℝ 4 (regRadialPow q δ : E → ℝ) := contDiff_regRadialPow q hδ
  have hΨ2 : ContDiff ℝ 2 (regRadialPow q δ : E → ℝ) := contDiff_regRadialPow q hδ
  set g := shiftedSphereRegMoment v q δ
  have hg_eq : g = fun w ↦
      ∫ u : sphere (0 : E) 1, regRadialPow q δ (v + Real.sqrt w • (u : E))
        ∂uniformSphereMeasure E :=
    funext (shiftedSphereRegMoment_eq_integral_regRadialPow v q δ)
  refine concaveOn_of_deriv2_nonpos (convex_Ici 0) (continuousOn_shiftedSphereRegMoment v q hδ)
    (fun t ht ↦ ?_) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · rw [interior_Ici] at ht
    rw [hg_eq]
    exact (hasDerivAt_integral_uniformSphereMeasure_shift_sqrt hΨ2 v ht).differentiableAt
      |>.differentiableWithinAt
  · rw [interior_Ici] at ht
    rw [hg_eq]
    exact (hasDerivAt_deriv_integral_uniformSphereMeasure_shift_sqrt hΨ4 v ht).differentiableAt
      |>.differentiableWithinAt
  · rw [interior_Ici] at ht
    rw [← iteratedDeriv_eq_iterate, hg_eq,
      iteratedDeriv_two_integral_uniformSphereMeasure_shift_sqrt hΨ4 v ht]
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (setIntegral_nonpos measurableSet_Ioo fun r hr ↦ ?_)
    refine mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hr.1.le _) (integral_nonpos fun x ↦ ?_)
    exact biharmonic_regRadialPow_nonpos hd hq1 hq2 hδ _

/-- **Convexity of `shiftedSphereMoment` on $[0, \infty)$ for $p \ge 2$, $d \ge 2$.** -/
theorem convexOn_shiftedSphereMoment (hd : 2 ≤ finrank ℝ E) (v : E) {p : ℝ} (hp2 : 2 ≤ p) :
    ConvexOn ℝ (Ici 0) (shiftedSphereMoment v p) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hp0 : 0 ≤ p := by linarith
  have hconv : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      shiftedSphereRegMoment v p δ (a • x + b • y) ≤
        a • shiftedSphereRegMoment v p δ x + b • shiftedSphereRegMoment v p δ y :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun δ hδ ↦
      (convexOn_shiftedSphereRegMoment hd v hp2 hδ).2 hx hy ha hb hab
  have hlhs := tendsto_shiftedSphereRegMoment_nhdsGT_zero v hp0 (a • x + b • y)
  have hrhs := ((tendsto_shiftedSphereRegMoment_nhdsGT_zero v hp0 x).const_smul a).add
    ((tendsto_shiftedSphereRegMoment_nhdsGT_zero v hp0 y).const_smul b)
  exact le_of_tendsto_of_tendsto hlhs hrhs hconv

/-- **Concavity of `shiftedSphereMoment` on $[0, \infty)$ for $1 \le q \le 2$, $d \ge 3$.** -/
theorem concaveOn_shiftedSphereMoment (hd : 3 ≤ finrank ℝ E) (v : E) {q : ℝ}
    (hq1 : 1 ≤ q) (hq2 : q ≤ 2) :
    ConcaveOn ℝ (Ici 0) (shiftedSphereMoment v q) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hq0 : 0 ≤ q := by linarith
  have hconc : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      a • shiftedSphereRegMoment v q δ x + b • shiftedSphereRegMoment v q δ y ≤
        shiftedSphereRegMoment v q δ (a • x + b • y) :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun δ hδ ↦
      (concaveOn_shiftedSphereRegMoment hd v hq1 hq2 hδ).2 hx hy ha hb hab
  have hlhs := ((tendsto_shiftedSphereRegMoment_nhdsGT_zero v hq0 x).const_smul a).add
    ((tendsto_shiftedSphereRegMoment_nhdsGT_zero v hq0 y).const_smul b)
  have hrhs := tendsto_shiftedSphereRegMoment_nhdsGT_zero v hq0 (a • x + b • y)
  exact le_of_tendsto_of_tendsto hlhs hrhs hconc

/-- **Monotonicity of `shiftedSphereRegMoment` on $[0, \infty)$ for $q \ge 0$, $d \ge 2$.** -/
theorem monotoneOn_shiftedSphereRegMoment (hd : 2 ≤ finrank ℝ E) (v : E) {q δ : ℝ}
    (hq : 0 ≤ q) (hδ : 0 < δ) :
    MonotoneOn (shiftedSphereRegMoment v q δ) (Ici 0) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hΨ2 : ContDiff ℝ 2 (regRadialPow q δ : E → ℝ) := contDiff_regRadialPow q hδ
  have hg_eq : shiftedSphereRegMoment v q δ = fun w ↦
      ∫ u : sphere (0 : E) 1, regRadialPow q δ (v + Real.sqrt w • (u : E))
        ∂uniformSphereMeasure E :=
    funext (shiftedSphereRegMoment_eq_integral_regRadialPow v q δ)
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (continuousOn_shiftedSphereRegMoment v q hδ)
    (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · rw [interior_Ici] at ht
    rw [hg_eq]
    exact (hasDerivAt_integral_uniformSphereMeasure_shift_sqrt hΨ2 v ht).differentiableAt
      |>.differentiableWithinAt
  · rw [interior_Ici] at ht
    rw [hg_eq, deriv_integral_uniformSphereMeasure_shift_sqrt hΨ2 v ht]
    refine mul_nonneg (by positivity) (integral_nonneg fun x ↦ ?_)
    exact laplacian_regRadialPow_nonneg hd hq hδ _

/-- **Radial monotonicity of `shiftedSphereMoment` on $[0, \infty)$ for $q \ge 0$, $d \ge 2$.** -/
theorem monotoneOn_shiftedSphereMoment (hd : 2 ≤ finrank ℝ E) (v : E) {q : ℝ} (hq : 0 ≤ q) :
    MonotoneOn (shiftedSphereMoment v q) (Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hle
  have hmono : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      shiftedSphereRegMoment v q δ t₁ ≤ shiftedSphereRegMoment v q δ t₂ :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun δ hδ ↦
      monotoneOn_shiftedSphereRegMoment hd v hq hδ ht₁ ht₂ hle
  exact le_of_tendsto_of_tendsto
    (tendsto_shiftedSphereRegMoment_nhdsGT_zero v hq t₁)
    (tendsto_shiftedSphereRegMoment_nhdsGT_zero v hq t₂)
    hmono

/-- In particular, for $q \ge 0$, $d \ge 2$, and $t \ge 0$,
$\|v\|^q \le \int_{S(E)} \|v + \sqrt{t}\,u\|^q\,\mathrm{d}\mu_{S(E)}(u)$. -/
theorem norm_rpow_le_shiftedSphereMoment (hd : 2 ≤ finrank ℝ E) (v : E) {q t : ℝ}
    (hq : 0 ≤ q) (ht : 0 ≤ t) :
    ‖v‖ ^ q ≤ shiftedSphereMoment v q t := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have h := monotoneOn_shiftedSphereMoment hd v hq (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  simpa using h

/-- **Bimonotonicity in norm and radius**: for $q \ge 0$, $d \ge 2$, if $\|v_1\| \le \|v_2\|$ and
$0 \le t_1 \le t_2$, then
$\int_{S(E)} \|v_1 + \sqrt{t_1}\,u\|^q\,\mathrm{d}\mu_{S(E)}(u) \le
\int_{S(E)} \|v_2 + \sqrt{t_2}\,u\|^q\,\mathrm{d}\mu_{S(E)}(u)$. -/
theorem shiftedSphereMoment_le_shiftedSphereMoment_of_norm_le (hd : 2 ≤ finrank ℝ E)
    {v₁ v₂ : E} (hv : ‖v₁‖ ≤ ‖v₂‖) {q t₁ t₂ : ℝ} (hq : 0 ≤ q) (ht₁ : 0 ≤ t₁) (ht : t₁ ≤ t₂) :
    shiftedSphereMoment v₁ q t₁ ≤ shiftedSphereMoment v₂ q t₂ := by
  have h1 : shiftedSphereMoment v₁ q t₁ ≤ shiftedSphereMoment v₁ q t₂ :=
    monotoneOn_shiftedSphereMoment hd v₁ hq (mem_Ici.mpr ht₁) (mem_Ici.mpr (ht₁.trans ht)) ht
  have hinvar : ∀ w₁ w₂ : E, ‖w₁‖ = ‖w₂‖ →
      shiftedSphereMoment w₁ q t₂ = shiftedSphereMoment w₂ q t₂ := by
    intro w₁ w₂ hw
    rcases eq_or_ne w₁ 0 with rfl | hw1
    · have hw2 : w₂ = 0 := norm_eq_zero.mp (by simpa using hw.symm)
      subst hw2; rfl
    · let U := (Submodule.orthogonal (ℝ ∙ (w₁ - w₂))).reflection
      have hUw1 : U w₁ = w₂ := Submodule.reflection_sub hw
      have hU_eq : ∀ u : sphere (0 : E) 1,
          ‖w₂ + Real.sqrt t₂ • (U (u : E))‖ ^ q = ‖w₁ + Real.sqrt t₂ • (u : E)‖ ^ q := fun u ↦ by
        rw [← hUw1, ← map_smul, ← map_add, U.norm_map]
      let g : sphere (0 : E) 1 → sphere (0 : E) 1 := Subtype.map U fun x hx ↦ by simpa using hx
      have hg : Measurable g := U.continuous.measurable.subtype_map _
      have hmap := U.map_uniformSphereMeasure
      have hmeas_int : AEStronglyMeasurable
          (fun u : sphere (0 : E) 1 ↦ ‖w₂ + Real.sqrt t₂ • (u : E)‖ ^ q)
          ((uniformSphereMeasure E).map g) :=
        ((continuous_norm.rpow_const fun _ ↦ Or.inr hq).comp
          (continuous_const.add (continuous_const.smul continuous_subtypeVal)))
          |>.aestronglyMeasurable
      rw [shiftedSphereMoment_def, shiftedSphereMoment_def]
      conv_rhs => rw [← hmap, integral_map hg.aemeasurable hmeas_int]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      exact (hU_eq u).symm
  rcases eq_or_ne v₂ 0 with rfl | hv2
  · have hv1 : v₁ = 0 := norm_eq_zero.mp (le_antisymm (by simpa using hv) (norm_nonneg _))
    subst hv1; exact h1
  · have hv2_pos : 0 < ‖v₂‖ := norm_pos_iff.mpr hv2
    have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    obtain ⟨x0, hx0⟩ := (NormedSpace.sphere_nonempty (E := E) (x := 0) (r := 1)).mpr zero_le_one
    let e0 : sphere (0 : E) 1 := ⟨x0, hx0⟩
    let w₁ : E := (‖v₁‖ / ‖v₂‖) • v₂
    have hw1_norm : ‖w₁‖ = ‖v₁‖ := by
      simp [w₁, norm_smul, Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hv2_pos.le),
        div_mul_cancel₀ _ hv2_pos.ne']
    have hv1_eq : shiftedSphereMoment v₁ q t₂ = shiftedSphereMoment w₁ q t₂ :=
      hinvar v₁ w₁ hw1_norm.symm
    have hprod_swap : ∀ a : ℝ, 0 ≤ a →
        shiftedSphereMoment (Real.sqrt a • (e0 : E)) q t₂ =
          ∫ u : sphere (0 : E) 1,
            shiftedSphereMoment (Real.sqrt t₂ • (u : E)) q a ∂uniformSphereMeasure E := by
      intro a ha
      let g_avg : sphere (0 : E) 1 × sphere (0 : E) 1 → ℝ :=
        fun p ↦ ‖Real.sqrt t₂ • (p.1 : E) + Real.sqrt a • (p.2 : E)‖ ^ q
      have hg_cont : Continuous g_avg :=
        (continuous_norm.rpow_const fun _ ↦ Or.inr hq).comp
          ((continuous_const.smul (continuous_subtypeVal.comp continuous_fst)).add
            (continuous_const.smul (continuous_subtypeVal.comp continuous_snd)))
      have hg_int : Integrable g_avg ((uniformSphereMeasure E).prod (uniformSphereMeasure E)) :=
        hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hswap : ∫ u : sphere (0 : E) 1, shiftedSphereMoment (Real.sqrt t₂ • (u : E)) q a
            ∂uniformSphereMeasure E =
          ∫ u' : sphere (0 : E) 1,
            ∫ u : sphere (0 : E) 1, ‖Real.sqrt a • (u' : E) + Real.sqrt t₂ • (u : E)‖ ^ q
              ∂uniformSphereMeasure E ∂uniformSphereMeasure E := by
        simp_rw [shiftedSphereMoment_def]
        rw [← integral_prod _ hg_int, integral_prod_symm _ hg_int]
        refine integral_congr_ae (ae_of_all _ fun u' ↦ ?_)
        refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
        dsimp only [g_avg]
        rw [add_comm]
      rw [hswap]
      have hconst : ∀ u' : sphere (0 : E) 1,
          (∫ u : sphere (0 : E) 1, ‖Real.sqrt a • (u' : E) + Real.sqrt t₂ • (u : E)‖ ^ q
            ∂uniformSphereMeasure E) =
            shiftedSphereMoment (Real.sqrt a • (e0 : E)) q t₂ := fun u' ↦ by
        rw [← shiftedSphereMoment_def]
        exact hinvar _ _ (by simp [norm_smul, norm_eq_of_mem_sphere])
      simp_rw [hconst, integral_const, probReal_univ, smul_eq_mul, one_mul]
    have h1_rep : shiftedSphereMoment w₁ q t₂ =
        ∫ u : sphere (0 : E) 1,
          shiftedSphereMoment (Real.sqrt t₂ • (u : E)) q (‖v₁‖ ^ 2) ∂uniformSphereMeasure E := by
      rw [← hprod_swap (‖v₁‖ ^ 2) (sq_nonneg _)]
      refine hinvar _ _ ?_
      simp [hw1_norm, norm_smul, Real.sqrt_sq (norm_nonneg _), norm_eq_of_mem_sphere]
    have h2_rep : shiftedSphereMoment v₂ q t₂ =
        ∫ u : sphere (0 : E) 1,
          shiftedSphereMoment (Real.sqrt t₂ • (u : E)) q (‖v₂‖ ^ 2) ∂uniformSphereMeasure E := by
      rw [← hprod_swap (‖v₂‖ ^ 2) (sq_nonneg _)]
      refine hinvar _ _ ?_
      simp [norm_smul, Real.sqrt_sq (norm_nonneg _), norm_eq_of_mem_sphere]
    have hcont_u : ∀ a : ℝ, Continuous fun u : sphere (0 : E) 1 ↦
        shiftedSphereMoment (Real.sqrt t₂ • (u : E)) q a := fun a ↦ by
      have hjoint : Continuous (fun (u₁ u₂ : sphere (0 : E) 1) ↦
          ‖Real.sqrt t₂ • (u₁ : E) + Real.sqrt a • (u₂ : E)‖ ^ q).uncurry :=
        (continuous_norm.rpow_const fun _ ↦ Or.inr hq).comp
          ((continuous_const.smul (continuous_subtypeVal.comp continuous_fst)).add
            (continuous_const.smul (continuous_subtypeVal.comp continuous_snd)))
      have heq : (fun u : sphere (0 : E) 1 ↦ shiftedSphereMoment (Real.sqrt t₂ • (u : E)) q a) =
          fun u₁ : sphere (0 : E) 1 ↦
            ∫ u₂ in Set.univ, ‖Real.sqrt t₂ • (u₁ : E) + Real.sqrt a • (u₂ : E)‖ ^ q
              ∂uniformSphereMeasure E := by
        ext u₁
        rw [shiftedSphereMoment_def, setIntegral_univ]
      rw [heq]
      exact continuous_parametric_integral_of_continuous (μ := uniformSphereMeasure E) hjoint
        isCompact_univ
    have h2 : shiftedSphereMoment w₁ q t₂ ≤ shiftedSphereMoment v₂ q t₂ := by
      rw [h1_rep, h2_rep]
      refine integral_mono
        ((hcont_u _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((hcont_u _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        fun u ↦ monotoneOn_shiftedSphereMoment hd (Real.sqrt t₂ • (u : E)) hq
          (mem_Ici.mpr (sq_nonneg _)) (mem_Ici.mpr (sq_nonneg _))
          (pow_le_pow_left₀ (norm_nonneg _) hv 2)
    exact h1.trans (hv1_eq.trans_le h2)

/-- In dimension $d \ge 2$, for $q \ge 0$ and $t \ge 0$,
$t^{q/2} \le \int_{S(E)} \|v + \sqrt{t}\,u\|^q\,\mathrm{d}\mu_{S(E)}(u)$. -/
theorem rpow_half_le_shiftedSphereMoment (hd : 2 ≤ finrank ℝ E) (v : E) {q t : ℝ}
    (hq : 0 ≤ q) (ht : 0 ≤ t) :
    t ^ (q / 2) ≤ shiftedSphereMoment v q t := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have h0 : shiftedSphereMoment (0 : E) q t = t ^ (q / 2) := by
    simp only [shiftedSphereMoment_def, zero_add, norm_smul, norm_eq_of_mem_sphere, mul_one,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), MeasureTheory.integral_const, probReal_univ,
      smul_eq_mul, one_mul]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht, show (1 / 2 : ℝ) * q = q / 2 by ring]
  rw [← h0]
  exact shiftedSphereMoment_le_shiftedSphereMoment_of_norm_le hd (by simp) hq ht le_rfl

/-- In dimension $d \ge 2$, for $q \ge 0$ and $t \ge 0$,
$\max\{\|v\|^q, t^{q/2}\} \le \int_{S(E)} \|v + \sqrt{t}\,u\|^q\,\mathrm{d}\mu_{S(E)}(u)$. -/
theorem max_le_shiftedSphereMoment (hd : 2 ≤ finrank ℝ E) (v : E) {q t : ℝ}
    (hq : 0 ≤ q) (ht : 0 ≤ t) :
    max (‖v‖ ^ q) (t ^ (q / 2)) ≤ shiftedSphereMoment v q t :=
  max_le (norm_rpow_le_shiftedSphereMoment hd v hq ht)
    (rpow_half_le_shiftedSphereMoment hd v hq ht)

/-- **Polar factorization of `uniformBallMeasure (0 : E) 1`.** In positive dimension $d$,
`uniformBallMeasure (0 : E) 1` is the pushforward of
`uniformSphereMeasure E × betaMeasure d 1` under $(u, r) \mapsto r \cdot u$. -/
theorem map_smul_prod_uniformSphereMeasure_betaMeasure [Nontrivial E] :
    ((uniformSphereMeasure E).prod (betaMeasure (finrank ℝ E) 1)).map
      (fun p : sphere (0 : E) 1 × ℝ ↦ p.2 • (p.1 : E)) =
      uniformBallMeasure (0 : E) 1 := by
  obtain ⟨x0, hx0⟩ := NormedSpace.sphere_nonempty (E := E) (x := 0) (r := 1) |>.mpr zero_le_one
  let e : sphere (0 : E) 1 := ⟨x0, hx0⟩
  have h1 := map_sphereDirection_prod_uniformBallMeasure e (0 : E) one_pos
  simp only [sub_zero, div_one] at h1
  have hmeas_smul : Measurable (fun p : sphere (0 : E) 1 × ℝ ↦ p.2 • (p.1 : E)) :=
    (continuous_snd.smul (continuous_subtypeVal.comp continuous_fst)).measurable
  rw [← h1, Measure.map_map hmeas_smul
    ((TauCeti.measurable_sphereDirection e).prodMk measurable_norm)]
  have hid : ((fun p : sphere (0 : E) 1 × ℝ ↦ p.2 • (p.1 : E)) ∘
      fun x : E ↦ (TauCeti.sphereDirection e x, ‖x‖)) = id := by
    funext x
    simp only [Function.comp_apply, id_eq]
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · exact TauCeti.norm_smul_sphereDirection e x
  rw [hid, Measure.map_id]

/-- In dimension $d \ge 2$, for $q \ge 0$ and any scalar $c \in \mathbb{R}$,
$\|v\|^q \le \int_{B(0, 1)} \|v + c x\|^q\,\mathrm{d}\mu_{B(E)}(x)$. -/
theorem norm_rpow_le_integral_uniformBallMeasure (hd : 2 ≤ finrank ℝ E) (v : E) (c : ℝ)
    {q : ℝ} (hq : 0 ≤ q) :
    ‖v‖ ^ q ≤ ∫ x, ‖v + c • x‖ ^ q ∂uniformBallMeasure (0 : E) 1 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hd_pos : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.mpr finrank_pos
  have : IsProbabilityMeasure (betaMeasure (finrank ℝ E) 1) :=
    isProbabilityMeasureBeta hd_pos one_pos
  have hmeas_smul : Measurable (fun p : sphere (0 : E) 1 × ℝ ↦ p.2 • (p.1 : E)) :=
    (continuous_snd.smul (continuous_subtypeVal.comp continuous_fst)).measurable
  have hmeas_f : AEStronglyMeasurable (fun x : E ↦ ‖v + c • x‖ ^ q)
      (((uniformSphereMeasure E).prod (betaMeasure (finrank ℝ E) 1)).map
        (fun p : sphere (0 : E) 1 × ℝ ↦ p.2 • (p.1 : E))) :=
    ((continuous_norm.rpow_const fun _ ↦ Or.inr hq).comp
      (continuous_const.add (continuous_const.smul continuous_id))).aestronglyMeasurable
  rw [← map_smul_prod_uniformSphereMeasure_betaMeasure (E := E),
    integral_map hmeas_smul.aemeasurable hmeas_f]
  let G : sphere (0 : E) 1 × ℝ → ℝ := fun p ↦ ‖v + (c * p.2) • (p.1 : E)‖ ^ q
  have hG_eq : (fun p : sphere (0 : E) 1 × ℝ ↦ ‖v + c • p.2 • (p.1 : E)‖ ^ q) = G := by
    funext p; simp [G, mul_smul]
  simp_rw [hG_eq]
  have hG_int : Integrable G ((uniformSphereMeasure E).prod (betaMeasure (finrank ℝ E) 1)) := by
    have hcont : Continuous G :=
      (continuous_norm.rpow_const fun _ ↦ Or.inr hq).comp
        (continuous_const.add ((continuous_const.mul continuous_snd).smul
          (continuous_subtypeVal.comp continuous_fst)))
    obtain ⟨B, hB⟩ := ((isCompact_univ : IsCompact (Set.univ : Set (sphere (0 : E) 1))).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn hcont.continuousOn
    refine Integrable.of_bound hcont.aestronglyMeasurable B ?_
    have hae_beta : ∀ᵐ r ∂betaMeasure (finrank ℝ E) 1, r ∈ Icc (0 : ℝ) 1 := by
      filter_upwards [ae_mem_Ioo_betaMeasure (finrank ℝ E) 1] with r hr
      exact ⟨hr.1.le, hr.2.le⟩
    have hae_prod : ∀ᵐ p ∂(uniformSphereMeasure E).prod (betaMeasure (finrank ℝ E) 1),
        p ∈ (Set.univ : Set (sphere (0 : E) 1)) ×ˢ Icc (0 : ℝ) 1 := by
      rw [Measure.ae_prod_mem_iff_ae_ae_mem (MeasurableSet.univ.prod measurableSet_Icc)]
      exact ae_of_all _ fun u ↦ hae_beta.mono fun r hr ↦ ⟨mem_univ u, hr⟩
    filter_upwards [hae_prod] with p hp
    exact hB p hp
  rw [integral_prod_symm _ hG_int]
  have hslice_ge : ∀ r : ℝ, ‖v‖ ^ q ≤ ∫ u : sphere (0 : E) 1, G (u, r) ∂uniformSphereMeasure E := by
    intro r
    have hsq : ∫ u : sphere (0 : E) 1, ‖v + (c * r) • (u : E)‖ ^ q ∂uniformSphereMeasure E =
        shiftedSphereMoment v q ((c * r) ^ 2) := by
      rw [shiftedSphereMoment_def, Real.sqrt_sq_eq_abs]
      rcases le_or_gt 0 (c * r) with hcr | hcr
      · rw [abs_of_nonneg hcr]
      · rw [abs_of_neg hcr]
        let negL : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
        let g : sphere (0 : E) 1 → sphere (0 : E) 1 :=
          Subtype.map negL fun x hx ↦ by simpa using hx
        have hg : Measurable g := negL.continuous.measurable.subtype_map _
        have hmeas_neg : AEStronglyMeasurable
            (fun u : sphere (0 : E) 1 ↦ ‖v + (c * r) • (u : E)‖ ^ q)
            ((uniformSphereMeasure E).map g) :=
          ((continuous_norm.rpow_const fun _ ↦ Or.inr hq).comp
            (continuous_const.add (continuous_const.smul continuous_subtypeVal)))
              |>.aestronglyMeasurable
        conv_lhs =>
          rw [← negL.map_uniformSphereMeasure, integral_map hg.aemeasurable hmeas_neg]
        refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
        have hgu : (g u : E) = -(u : E) := by
          dsimp only [g]
          rw [Subtype.map_coe]
          simp [negL]
        dsimp only
        rw [hgu, smul_neg, neg_smul]
    dsimp [G]
    rw [hsq]
    exact norm_rpow_le_shiftedSphereMoment hd v hq (sq_nonneg _)
  calc ‖v‖ ^ q
      = ∫ _, ‖v‖ ^ q ∂betaMeasure (finrank ℝ E) 1 := by simp [probReal_univ]
    _ ≤ ∫ r, (∫ u : sphere (0 : E) 1, G (u, r) ∂uniformSphereMeasure E)
          ∂betaMeasure (finrank ℝ E) 1 :=
        integral_mono (integrable_const _) hG_int.integral_prod_right hslice_ge

end ShiftedMoments

end ProbabilityTheory
