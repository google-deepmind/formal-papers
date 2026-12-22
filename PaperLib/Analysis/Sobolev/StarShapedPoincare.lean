/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.SegmentIncrement
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Sobolev
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Analysis.Sobolev.Wkp.MeyersSerrin
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Average.Oscillation
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Poincaré–Wirtinger Inequalities on Star-Shaped Domains

Reusable Poincaré–Wirtinger infrastructure on bounded open star-convex subsets `Ω` of a
finite-dimensional real inner product (or normed) space `E`, under standard Lean axioms. Unlike
convex-domain estimates, star-convexity about a single point `x₀ ∈ Ω` allows non-convex domains
and boundary cusps (for instance, the planar quadratic cusp `(0, 1) × {y | |y| < x²}`) without
requiring any Lipschitz or cone condition at the boundary.

The proof picks an inner ball `B₀ = B(x₀, r₀) ⊆ Ω` and an outer ball `Ω ⊆ B(x₀, R)`, sets
`t₀ = r₀ / R ∈ (0, 1]`, and compares `u(x)` with the inner-ball mean `m₀ = ⨍_{B₀} u` by
integrating along the radial segment from `x₀ + t₀ (x - x₀) ∈ B₀` to `x`. Hölder's inequality,
Fubini's theorem (`MeasureTheory.lintegral_lintegral_swap`), homothety scaling
(`MeasureTheory.Measure.lintegral_comp_homothety`), and the convex Poincaré–Wirtinger inequality on
`B₀` (`TauCeti.lintegral_enorm_sub_setAverage_rpow_le_of_convex`) bound `‖u - m₀‖_{Lᵖ(Ω)}`, and the
factor-two mean-comparison inequality converts `m₀` to `⨍_Ω u`. Meyers–Serrin density
(`TauCeti.Wkp.dense_contDiffOn_representatives`) and closedness of the Poincaré locus
(`TauCeti.W1p.isClosed_setOf_eLpNorm_value_sub_setAverage_le`) then extend the inequality from
`C^∞(Ω)` to all of `W^{1,p}(Ω)`.

## Main declarations

* `MeasureTheory.IsPoincareDomain`, `MeasureTheory.isPoincareDomain_def`,
  `MeasureTheory.isPoincareDomain_iff`: predicate for an open set `Ω` supporting a `W^{1,p}(Ω)`
  Poincaré–Wirtinger inequality.
* `MeasureTheory.starConvexPoincareConst`: explicit geometric constant
  `2 (R / r₀)ⁿ (R - r₀ + 2ⁿ⁺¹ r₀)` depending only on dimension and inner/outer radii `(r₀, R)`.
* `MeasureTheory.eLpNorm_sub_setAverage_le_of_starConvex_of_ball`,
  `MeasureTheory.lintegral_enorm_sub_setAverage_rpow_le_of_starConvex_of_ball`,
  `MeasureTheory.eLpNorm_sub_setAverage_le_of_starConvex`,
  `MeasureTheory.lintegral_enorm_sub_setAverage_rpow_le_of_starConvex`: star-shaped
  Poincaré–Wirtinger inequalities for `C¹` functions on bounded open star-convex domains.
* `MeasureTheory.eLpNorm_value_sub_setAverage_le_of_starConvex_of_ball`,
  `MeasureTheory.eLpNorm_value_sub_setAverage_le_of_starConvex`,
  `MeasureTheory.isPoincareDomain_of_starConvex`: Sobolev `W^{1,p}(Ω)` extension on bounded open
  star-convex domains (`1 ≤ p < ∞`).
* `MeasureTheory.isPoincareDomain_of_convex`, `MeasureTheory.isPoincareDomain_of_eq_ball`:
  specialization to bounded convex open sets and Euclidean balls.
* `MeasureTheory.isPoincareDomain_unitBall`, `MeasureTheory.quadraticCuspDomain`,
  `MeasureTheory.starConvex_quadraticCuspDomain`, `MeasureTheory.not_convex_quadraticCuspDomain`,
  `MeasureTheory.isPoincareDomain_quadraticCuspDomain`: positive witnesses on the unit ball and a
  non-convex planar quadratic cusp.
* `MeasureTheory.not_isPoincareDomain_top`, `MeasureTheory.disconnectedIntervals`,
  `MeasureTheory.not_isPoincareDomain_disconnectedIntervals`: negative witnesses showing failure on
  unbounded spaces and disconnected bounded open domains.

## References

* Shusen Ding, Dylan Helliwell, Gavin Pandya, Arya Yae, *Further Study on Domains and
  Quasihyperbolic Distances*, arXiv:2207.08039 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace MeasureTheory

open Bornology Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### Section 1: Poincaré Domains and Mean Comparison -/

section DomainDef

/-- An open set `Ω` is a **Poincaré domain** for exponent `p` and additive Haar measure `μ` if
there is a finite constant `C ≥ 0` bounding the `Lᵖ(Ω)` deviation of every `u ∈ W^{1,p}(Ω)` from
its mean over `Ω` by `C` times the `Lᵖ(Ω)` norm of its weak gradient. -/
def IsPoincareDomain {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [OpensMeasurableSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E) (p : ℝ≥0∞) [Fact (1 ≤ p)] : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ u : W1p μ Ω p,
    eLpNorm (fun x ↦ W1p.value u x - ⨍ y in (Ω : Set E), W1p.value u y ∂μ) p
        (μ.restrict Ω) ≤
      ENNReal.ofReal C * ‖W1p.gradient u‖ₑ

/-- Definitional unfolding of `MeasureTheory.IsPoincareDomain`. -/
theorem isPoincareDomain_def {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [OpensMeasurableSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsPoincareDomain μ Ω p =
      (∃ C : ℝ, 0 ≤ C ∧ ∀ u : W1p μ Ω p,
        eLpNorm (fun x ↦ W1p.value u x - ⨍ y in (Ω : Set E), W1p.value u y ∂μ) p
            (μ.restrict Ω) ≤
          ENNReal.ofReal C * ‖W1p.gradient u‖ₑ) :=
  rfl

/-- Characterization of `MeasureTheory.IsPoincareDomain`. -/
@[simp, grind =]
theorem isPoincareDomain_iff {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [OpensMeasurableSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsPoincareDomain μ Ω p ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ u : W1p μ Ω p,
        eLpNorm (fun x ↦ W1p.value u x - ⨍ y in (Ω : Set E), W1p.value u y ∂μ) p
            (μ.restrict Ω) ≤
          ENNReal.ofReal C * ‖W1p.gradient u‖ₑ :=
  Iff.rfl

/-- Any set of measure zero (in particular the empty open set) is a Poincaré domain with constant
`0`. -/
theorem isPoincareDomain_of_measure_eq_zero {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [OpensMeasurableSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E} (hΩ : μ (Ω : Set E) = 0)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsPoincareDomain μ Ω p := by
  refine ⟨0, le_rfl, fun u ↦ ?_⟩
  simp [Measure.restrict_eq_zero.2 hΩ]

end DomainDef

/-! ### Section 2: Geometric Constant and Star-Shaped `C¹` Poincaré–Wirtinger Inequality -/

section StarConvexC1

/-- Explicit geometric Poincaré–Wirtinger constant
`2 * (R / r₀) ^ n * ((R - r₀) + 2 ^ (n + 1) * r₀)` for a domain in dimension `n` containing
`B(x₀, r₀)` and contained in `B(x₀, R)`. -/
def starConvexPoincareConst (n : ℕ) (r₀ R : ℝ) : ℝ :=
  2 * (R / r₀) ^ n * ((R - r₀) + 2 ^ (n + 1) * r₀)

/-- Definitional unfolding of `MeasureTheory.starConvexPoincareConst`. -/
theorem starConvexPoincareConst_def (n : ℕ) (r₀ R : ℝ) :
    starConvexPoincareConst n r₀ R = 2 * (R / r₀) ^ n * ((R - r₀) + 2 ^ (n + 1) * r₀) :=
  rfl

/-- Nonnegativity of `MeasureTheory.starConvexPoincareConst` whenever `0 < r₀ ≤ R`. -/
theorem starConvexPoincareConst_nonneg {n : ℕ} {r₀ R : ℝ} (hr₀ : 0 < r₀) (hr₀R : r₀ ≤ R) :
    0 ≤ starConvexPoincareConst n r₀ R := by
  have hR : 0 < R := hr₀.trans_le hr₀R
  have hsub : 0 ≤ R - r₀ := sub_nonneg.2 hr₀R
  unfold starConvexPoincareConst
  positivity

/-- Positivity of `MeasureTheory.starConvexPoincareConst` whenever `0 < r₀ ≤ R`. -/
theorem starConvexPoincareConst_pos {n : ℕ} {r₀ R : ℝ} (hr₀ : 0 < r₀) (hr₀R : r₀ ≤ R) :
    0 < starConvexPoincareConst n r₀ R := by
  have hR : 0 < R := hr₀.trans_le hr₀R
  have hsub : 0 ≤ R - r₀ := sub_nonneg.2 hr₀R
  unfold starConvexPoincareConst
  positivity

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {μ : Measure E} [μ.IsAddHaarMeasure]

omit [CompleteSpace F] in
/-- Radial segment estimate: bounding the `Lᵖ(Ω)` norm of `x ↦ u x - u (x₀ + (r₀ / R) • (x - x₀))`
in terms of the `Lᵖ(Ω)` norm of `fderiv ℝ u` on a star-convex open set `Ω ⊆ B(x₀, R)`. -/
private lemma eLpNorm_sub_homothety_le_of_starConvex
    {Ω : Set E} (hΩ : IsOpen Ω) {x₀ : E} (hstar : StarConvex ℝ x₀ Ω)
    {r₀ R : ℝ} (hr₀ : 0 < r₀) (hr₀R : r₀ ≤ R) (hΩR : Ω ⊆ ball x₀ R)
    {u : E → F} (hu : ContDiffOn ℝ 1 u Ω) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) :
    eLpNorm (fun x ↦ u x - u (x₀ + (r₀ / R) • (x - x₀))) p (μ.restrict Ω) ≤
      ENNReal.ofReal ((R / r₀) ^ finrank ℝ E * (R - r₀)) *
        eLpNorm (fderiv ℝ u) p (μ.restrict Ω) := by
  classical
  set n : ℕ := finrank ℝ E
  set t₀ : ℝ := r₀ / R
  have hR : 0 < R := hr₀.trans_le hr₀R
  have ht₀ : 0 < t₀ := div_pos hr₀ hR
  have ht₀1 : t₀ ≤ 1 := (div_le_one hR).2 hr₀R
  have hRr₀ : 1 ≤ R / r₀ := (one_le_div hr₀).2 hr₀R
  set q : ℝ := p.toReal
  have hq : 1 ≤ q := by simpa using ENNReal.toReal_mono hp' hp
  have hq0 : 0 < q := one_pos.trans_le hq
  -- Measurability of the difference `x ↦ u x - u (x₀ + t₀ • (x - x₀))` on `Ω`.
  have hγ_maps : MapsTo (fun x : E ↦ x₀ + t₀ • (x - x₀)) Ω Ω := fun x hx ↦
    hstar.add_smul_sub_mem hx ht₀.le ht₀1
  have hγ_cont : Continuous (fun x : E ↦ x₀ + t₀ • (x - x₀)) := by fun_prop
  have hum : AEStronglyMeasurable
      (fun x ↦ u x - u (x₀ + t₀ • (x - x₀))) (μ.restrict Ω) :=
    ((hu.continuousOn).sub (hu.continuousOn.comp hγ_cont.continuousOn hγ_maps)).aestronglyMeasurable
      hΩ.measurableSet
  -- The extended norm of `fderiv ℝ u`, extended by zero outside `Ω`.
  set g : E → ℝ≥0∞ := Ω.indicator fun w ↦ ‖fderiv ℝ u w‖ₑ with hg_def
  have hcont : ContinuousOn (fderiv ℝ u) Ω := hu.continuousOn_fderiv_of_isOpen hΩ le_rfl
  have hg_meas : Measurable g := by
    rw [hg_def, ← piecewise_eq_indicator]
    exact hcont.eNorm.measurable_piecewise continuousOn_const hΩ.measurableSet
  -- Pointwise segment bound along `τ ∈ [0, 1]` from `x₀ + t₀ • (x - x₀)` to `x`.
  have hpt : ∀ x ∈ Ω, ‖u x - u (x₀ + t₀ • (x - x₀))‖ₑ ^ q ≤
      ENNReal.ofReal ((R - r₀) ^ q) *
        ∫⁻ τ in Ioc (0 : ℝ) 1, g (x₀ + (t₀ + τ * (1 - t₀)) • (x - x₀)) ^ q := by
    intro x hx
    set y : E := x₀ + t₀ • (x - x₀)
    set h : E := (1 - t₀) • (x - x₀)
    have hyh : y + h = x := by
      dsimp only [y, h]
      rw [add_assoc, ← add_smul, add_sub_cancel, one_smul, add_sub_cancel]
    have hmem : ∀ τ ∈ Icc (0 : ℝ) 1, y + τ • h ∈ Ω := by
      intro τ hτ
      have hsub : y + τ • h = x₀ + (t₀ + τ * (1 - t₀)) • (x - x₀) := by
        dsimp only [y, h]
        rw [smul_smul, add_assoc, ← add_smul]
      rw [hsub]
      refine hstar.add_smul_sub_mem hx ?_ ?_
      · exact add_nonneg ht₀.le (mul_nonneg hτ.1 (sub_nonneg.2 ht₀1))
      · have : τ * (1 - t₀) ≤ 1 - t₀ := mul_le_of_le_one_left (sub_nonneg.2 ht₀1) hτ.2
        linarith
    have hseg := enorm_sub_le_lintegral_enorm_fderiv_apply (u := u) y h
      (fun τ hτ ↦ (hu.differentiableOn one_ne_zero _ (hmem τ hτ)).differentiableAt
        (hΩ.mem_nhds (hmem τ hτ)))
    rw [hyh] at hseg
    have hh_le : ‖h‖ₑ ≤ ENNReal.ofReal (R - r₀) := by
      have hxR : ‖x - x₀‖ ≤ R := (mem_ball_iff_norm.1 (hΩR hx)).le
      have hnorm : ‖h‖ ≤ R - r₀ := by
        dsimp only [h]
        rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht₀1)]
        calc (1 - t₀) * ‖x - x₀‖ ≤ (1 - t₀) * R :=
              mul_le_mul_of_nonneg_left hxR (sub_nonneg.2 ht₀1)
          _ = R - r₀ := by
              dsimp only [t₀]
              field_simp
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hnorm
    have hseg' : ‖u x - u y‖ₑ ≤ ENNReal.ofReal (R - r₀) *
        ∫⁻ τ in Ioc (0 : ℝ) 1, g (x₀ + (t₀ + τ * (1 - t₀)) • (x - x₀)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_congr Ioc_ae_eq_Icc]
      refine hseg.trans (setLIntegral_mono' measurableSet_Icc fun τ hτ ↦ ?_)
      have hsub : y + τ • h = x₀ + (t₀ + τ * (1 - t₀)) • (x - x₀) := by
        dsimp only [y, h]
        rw [smul_smul, add_assoc, ← add_smul]
      have hτmem : x₀ + (t₀ + τ * (1 - t₀)) • (x - x₀) ∈ Ω := hsub ▸ hmem τ hτ
      have hg_eq : g (y + τ • h) = ‖fderiv ℝ u (y + τ • h)‖ₑ := by
        rw [hsub, hg_def, indicator_of_mem hτmem]
      rw [← hsub, hg_eq]
      calc ‖fderiv ℝ u (y + τ • h) h‖ₑ
          ≤ ‖fderiv ℝ u (y + τ • h)‖ₑ * ‖h‖ₑ := ContinuousLinearMap.le_opENorm _ _
        _ ≤ ‖fderiv ℝ u (y + τ • h)‖ₑ * ENNReal.ofReal (R - r₀) := mul_le_mul_right hh_le _
        _ = ENNReal.ofReal (R - r₀) * ‖fderiv ℝ u (y + τ • h)‖ₑ := mul_comm _ _
    have hholder : (∫⁻ τ in Ioc (0 : ℝ) 1, g (x₀ + (t₀ + τ * (1 - t₀)) • (x - x₀))) ^ q ≤
        ∫⁻ τ in Ioc (0 : ℝ) 1, g (x₀ + (t₀ + τ * (1 - t₀)) • (x - x₀)) ^ q := by
      have hvol : (volume.restrict (Ioc (0 : ℝ) 1)) univ = 1 := by
        rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]
      have hrp := rpow_lintegral_le_measure_univ_rpow_mul (μ := volume.restrict (Ioc (0 : ℝ) 1))
        (u := fun τ ↦ g (x₀ + (t₀ + τ * (1 - t₀)) • (x - x₀))) hq
      rwa [hvol, ENNReal.one_rpow, one_mul] at hrp
    calc ‖u x - u y‖ₑ ^ q
        ≤ (ENNReal.ofReal (R - r₀) *
            ∫⁻ τ in Ioc (0 : ℝ) 1, g (x₀ + (t₀ + τ * (1 - t₀)) • (x - x₀))) ^ q :=
          ENNReal.rpow_le_rpow hseg' hq0.le
      _ = ENNReal.ofReal ((R - r₀) ^ q) *
            (∫⁻ τ in Ioc (0 : ℝ) 1, g (x₀ + (t₀ + τ * (1 - t₀)) • (x - x₀))) ^ q := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
            ← ENNReal.ofReal_rpow_of_nonneg (sub_nonneg.2 hr₀R) hq0.le]
      _ ≤ ENNReal.ofReal ((R - r₀) ^ q) *
            ∫⁻ τ in Ioc (0 : ℝ) 1, g (x₀ + (t₀ + τ * (1 - t₀)) • (x - x₀)) ^ q :=
          mul_le_mul_right hholder _
  -- Integrate over `x ∈ Ω`, swap integrals, and apply homothety scaling.
  have hΩ_fin : μ Ω < ∞ := (measure_mono hΩR).trans_lt measure_ball_lt_top
  have : SigmaFinite (μ.restrict Ω) := (isFiniteMeasure_restrict.2 hΩ_fin.ne).toSigmaFinite
  have : SigmaFinite (volume.restrict (Ioc (0 : ℝ) 1)) :=
    (isFiniteMeasure_restrict.2 (by simp)).toSigmaFinite
  have hswap_meas : Measurable (Function.uncurry fun x (τ : ℝ) ↦
      g (x₀ + (t₀ + τ * (1 - t₀)) • (x - x₀)) ^ q) :=
    (hg_meas.comp (by fun_prop)).pow_const q
  have hhom (τ : ℝ) (hτ : τ ∈ Ioc (0 : ℝ) 1) :
      ∫⁻ x in Ω, g (x₀ + (t₀ + τ * (1 - t₀)) • (x - x₀)) ^ q ∂μ ≤
        ENNReal.ofReal ((R / r₀) ^ n) * ∫⁻ w in Ω, ‖fderiv ℝ u w‖ₑ ^ q ∂μ := by
    set s : ℝ := t₀ + τ * (1 - t₀)
    have hs_ge : t₀ ≤ s := le_add_of_nonneg_right (mul_nonneg hτ.1.le (sub_nonneg.2 ht₀1))
    have hs_pos : 0 < s := ht₀.trans_le hs_ge
    have hs_inv : |(s ^ n)⁻¹| ≤ (R / r₀) ^ n := by
      rw [abs_of_nonneg (by positivity)]
      have hpow : t₀ ^ n ≤ s ^ n := pow_le_pow_left₀ ht₀.le hs_ge n
      calc (s ^ n)⁻¹ ≤ (t₀ ^ n)⁻¹ := inv_anti₀ (pow_pos ht₀ n) hpow
        _ = (R / r₀) ^ n := by
            dsimp only [t₀]
            rw [← inv_pow, inv_div]
    calc ∫⁻ x in Ω, g (x₀ + s • (x - x₀)) ^ q ∂μ
        ≤ ∫⁻ x, g (x₀ + s • (x - x₀)) ^ q ∂μ := setLIntegral_le_lintegral _ _
      _ = ∫⁻ x, g (AffineMap.homothety x₀ s x) ^ q ∂μ := by
          refine lintegral_congr fun x ↦ ?_
          rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, add_comm]
      _ = ENNReal.ofReal |(s ^ n)⁻¹| * ∫⁻ w, g w ^ q ∂μ :=
          Measure.lintegral_comp_homothety μ (fun w ↦ g w ^ q) x₀ hs_pos.ne'
      _ ≤ ENNReal.ofReal ((R / r₀) ^ n) * ∫⁻ w, g w ^ q ∂μ :=
          mul_le_mul_left (ENNReal.ofReal_le_ofReal hs_inv) _
      _ = ENNReal.ofReal ((R / r₀) ^ n) * ∫⁻ w in Ω, ‖fderiv ℝ u w‖ₑ ^ q ∂μ := by
          congr 1
          rw [← lintegral_indicator hΩ.measurableSet]
          refine lintegral_congr fun w ↦ ?_
          by_cases hw : w ∈ Ω
          · simp [g, hw]
          · simp [g, hw, ENNReal.zero_rpow_of_pos hq0]
  have hint_bound : ∫⁻ x in Ω, ‖u x - u (x₀ + t₀ • (x - x₀))‖ₑ ^ q ∂μ ≤
      ENNReal.ofReal (((R / r₀) ^ n * (R - r₀)) ^ q) * ∫⁻ w in Ω, ‖fderiv ℝ u w‖ₑ ^ q ∂μ := by
    have hpow_le : (R / r₀) ^ n ≤ ((R / r₀) ^ n) ^ q :=
      Real.self_le_rpow_of_one_le (one_le_pow₀ hRr₀) hq
    calc ∫⁻ x in Ω, ‖u x - u (x₀ + t₀ • (x - x₀))‖ₑ ^ q ∂μ
        ≤ ∫⁻ x in Ω, ENNReal.ofReal ((R - r₀) ^ q) *
            ∫⁻ τ in Ioc (0 : ℝ) 1, g (x₀ + (t₀ + τ * (1 - t₀)) • (x - x₀)) ^ q ∂volume ∂μ :=
          setLIntegral_mono' hΩ.measurableSet hpt
      _ = ENNReal.ofReal ((R - r₀) ^ q) *
            ∫⁻ x in Ω, ∫⁻ τ in Ioc (0 : ℝ) 1,
              g (x₀ + (t₀ + τ * (1 - t₀)) • (x - x₀)) ^ q ∂volume ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal ((R - r₀) ^ q) *
            ∫⁻ τ in Ioc (0 : ℝ) 1, ∫⁻ x in Ω,
              g (x₀ + (t₀ + τ * (1 - t₀)) • (x - x₀)) ^ q ∂μ ∂volume := by
          rw [lintegral_lintegral_swap hswap_meas.aemeasurable]
      _ ≤ ENNReal.ofReal ((R - r₀) ^ q) *
            ∫⁻ _ in Ioc (0 : ℝ) 1,
              ENNReal.ofReal ((R / r₀) ^ n) * ∫⁻ w in Ω, ‖fderiv ℝ u w‖ₑ ^ q ∂μ ∂volume := by
          refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioc hhom) _
      _ = ENNReal.ofReal ((R - r₀) ^ q) *
            (ENNReal.ofReal ((R / r₀) ^ n) * ∫⁻ w in Ω, ‖fderiv ℝ u w‖ₑ ^ q ∂μ) := by
          rw [setLIntegral_const, show volume (Ioc (0 : ℝ) 1) = 1 by simp, mul_one]
      _ = (ENNReal.ofReal ((R / r₀) ^ n) * ENNReal.ofReal ((R - r₀) ^ q)) *
            ∫⁻ w in Ω, ‖fderiv ℝ u w‖ₑ ^ q ∂μ := by ring
      _ ≤ ENNReal.ofReal (((R / r₀) ^ n * (R - r₀)) ^ q) *
            ∫⁻ w in Ω, ‖fderiv ℝ u w‖ₑ ^ q ∂μ := by
          gcongr
          rw [← ENNReal.ofReal_mul (pow_nonneg (div_nonneg hR.le hr₀.le) n),
            Real.mul_rpow (pow_nonneg (div_nonneg hR.le hr₀.le) n) (sub_nonneg.2 hr₀R)]
          exact ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg (sub_nonneg.2 hr₀R) q))
  exact eLpNorm_le_eLpNorm_of_lintegral_rpow_le
    (mul_nonneg (pow_nonneg (div_nonneg hR.le hr₀.le) n) (sub_nonneg.2 hr₀R)) hp' hum hint_bound

/-- Inner-ball mean transfer: bounding
`‖x ↦ u (x₀ + (r₀ / R) • (x - x₀)) - ⨍_{B(x₀, r₀)} u‖_{Lᵖ(Ω)}` by
`((R / r₀) ^ n * (2 ^ (n + 1) * r₀)) * ‖Du‖_{Lᵖ(Ω)}`. -/
private lemma eLpNorm_homothety_sub_ballAverage_le_of_starConvex
    {Ω : Set E} (hΩ : IsOpen Ω)
    {x₀ : E} {r₀ R : ℝ} (hr₀ : 0 < r₀) (hr₀R : r₀ ≤ R) (hB₀ : ball x₀ r₀ ⊆ Ω) (hΩR : Ω ⊆ ball x₀ R)
    {u : E → F} (hu : ContDiffOn ℝ 1 u Ω) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) :
    eLpNorm (fun x ↦ u (x₀ + (r₀ / R) • (x - x₀)) - ⨍ y in ball x₀ r₀, u y ∂μ) p
        (μ.restrict Ω) ≤
      ENNReal.ofReal ((R / r₀) ^ finrank ℝ E * (2 ^ (finrank ℝ E + 1) * r₀)) *
        eLpNorm (fderiv ℝ u) p (μ.restrict Ω) := by
  set n : ℕ := finrank ℝ E
  set t₀ : ℝ := r₀ / R
  set B₀ : Set E := ball x₀ r₀
  set m₀ : F := ⨍ y in B₀, u y ∂μ
  have hR : 0 < R := hr₀.trans_le hr₀R
  have ht₀ : 0 < t₀ := div_pos hr₀ hR
  have hRr₀ : 1 ≤ R / r₀ := (one_le_div hr₀).2 hr₀R
  set q : ℝ := p.toReal
  have hq : 1 ≤ q := by simpa using ENNReal.toReal_mono hp' hp
  have hq0 : 0 < q := one_pos.trans_le hq
  -- For `x ∈ Ω`, `x₀ + t₀ • (x - x₀)` lands inside `B₀ = ball x₀ r₀ ⊆ Ω`.
  have hγ_ball : MapsTo (fun x : E ↦ x₀ + t₀ • (x - x₀)) Ω B₀ := by
    intro x hx
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht₀.le]
    have hxR : ‖x - x₀‖ < R := mem_ball_iff_norm.1 (hΩR hx)
    calc t₀ * ‖x - x₀‖ < t₀ * R := mul_lt_mul_of_pos_left hxR ht₀
      _ = r₀ := by dsimp only [t₀]; field_simp
  have hγ_cont : Continuous (fun x : E ↦ x₀ + t₀ • (x - x₀)) := by fun_prop
  have hum : AEStronglyMeasurable (fun x ↦ u (x₀ + t₀ • (x - x₀)) - m₀) (μ.restrict Ω) :=
    ((hu.continuousOn.comp hγ_cont.continuousOn (hγ_ball.mono_right hB₀)).sub
      continuousOn_const).aestronglyMeasurable hΩ.measurableSet
  -- Convex Poincaré–Wirtinger inequality on `B₀ = ball x₀ r₀`.
  have hB₀_pos : μ B₀ ≠ 0 := (measure_ball_pos μ x₀ hr₀).ne'
  have hconv := lintegral_enorm_sub_setAverage_rpow_le_of_convex (μ := μ)
    (convex_ball x₀ r₀) isBounded_ball (hu.mono hB₀) subset_rfl hB₀_pos hq
  have hconst_ball :
      μ.real (ball (0 : E) 1) * diam B₀ ^ (n + 1) / μ.real B₀ ≤ 2 ^ (n + 1) * r₀ :=
    μ.addHaar_real_ball_mul_diam_ball_pow_div_le x₀ hr₀
  have hB₀_bound : ∫⁻ w in B₀, ‖u w - m₀‖ₑ ^ q ∂μ ≤
      ENNReal.ofReal ((2 ^ (n + 1) * r₀) ^ q) * ∫⁻ w in Ω, ‖fderiv ℝ u w‖ₑ ^ q ∂μ := by
    refine hconv.trans ?_
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (lintegral_mono_set hB₀)
    exact Real.rpow_le_rpow
      (div_nonneg (mul_nonneg measureReal_nonneg (pow_nonneg diam_nonneg _)) measureReal_nonneg)
      hconst_ball hq0.le
  -- Homothety change of variables `w = x₀ + t₀ • (x - x₀)` on the `B₀`-indicator.
  set h : E → ℝ≥0∞ := B₀.indicator fun w ↦ ‖u w - m₀‖ₑ ^ q
  have hhom : ∫⁻ x in Ω, ‖u (x₀ + t₀ • (x - x₀)) - m₀‖ₑ ^ q ∂μ ≤
      ENNReal.ofReal ((R / r₀) ^ n) * ∫⁻ w in B₀, ‖u w - m₀‖ₑ ^ q ∂μ := by
    calc ∫⁻ x in Ω, ‖u (x₀ + t₀ • (x - x₀)) - m₀‖ₑ ^ q ∂μ
        = ∫⁻ x in Ω, h (x₀ + t₀ • (x - x₀)) ∂μ :=
          setLIntegral_congr_fun hΩ.measurableSet fun x hx ↦ by
            simp [h, indicator_of_mem (hγ_ball hx)]
      _ ≤ ∫⁻ x, h (x₀ + t₀ • (x - x₀)) ∂μ := setLIntegral_le_lintegral _ _
      _ = ∫⁻ x, h (AffineMap.homothety x₀ t₀ x) ∂μ := by
          refine lintegral_congr fun x ↦ ?_
          rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, add_comm]
      _ = ENNReal.ofReal |(t₀ ^ n)⁻¹| * ∫⁻ w, h w ∂μ :=
          Measure.lintegral_comp_homothety μ h x₀ ht₀.ne'
      _ = ENNReal.ofReal ((R / r₀) ^ n) * ∫⁻ w in B₀, ‖u w - m₀‖ₑ ^ q ∂μ := by
          rw [abs_of_nonneg (by positivity), lintegral_indicator measurableSet_ball]
          dsimp only [t₀]
          rw [← inv_pow, inv_div]
  have hpow_le : (R / r₀) ^ n ≤ ((R / r₀) ^ n) ^ q :=
    Real.self_le_rpow_of_one_le (one_le_pow₀ hRr₀) hq
  have hint_bound : ∫⁻ x in Ω, ‖u (x₀ + t₀ • (x - x₀)) - m₀‖ₑ ^ q ∂μ ≤
      ENNReal.ofReal (((R / r₀) ^ n * (2 ^ (n + 1) * r₀)) ^ q) *
        ∫⁻ w in Ω, ‖fderiv ℝ u w‖ₑ ^ q ∂μ := by
    calc ∫⁻ x in Ω, ‖u (x₀ + t₀ • (x - x₀)) - m₀‖ₑ ^ q ∂μ
        ≤ ENNReal.ofReal ((R / r₀) ^ n) *
            (ENNReal.ofReal ((2 ^ (n + 1) * r₀) ^ q) * ∫⁻ w in Ω, ‖fderiv ℝ u w‖ₑ ^ q ∂μ) :=
          hhom.trans (mul_le_mul_right hB₀_bound _)
      _ = (ENNReal.ofReal ((R / r₀) ^ n) * ENNReal.ofReal ((2 ^ (n + 1) * r₀) ^ q)) *
            ∫⁻ w in Ω, ‖fderiv ℝ u w‖ₑ ^ q ∂μ := by ring
      _ ≤ ENNReal.ofReal (((R / r₀) ^ n * (2 ^ (n + 1) * r₀)) ^ q) *
            ∫⁻ w in Ω, ‖fderiv ℝ u w‖ₑ ^ q ∂μ := by
          gcongr
          rw [← ENNReal.ofReal_mul (pow_nonneg (div_nonneg hR.le hr₀.le) n),
            Real.mul_rpow (pow_nonneg (div_nonneg hR.le hr₀.le) n) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hpow_le
            (Real.rpow_nonneg (by positivity) q))
  exact eLpNorm_le_eLpNorm_of_lintegral_rpow_le
    (mul_nonneg (pow_nonneg (div_nonneg hR.le hr₀.le) n) (by positivity)) hp' hum hint_bound

/-- **Explicit-constant star-shaped Poincaré–Wirtinger inequality for `C¹` functions** in `Lᵖ`
norm (`1 ≤ p < ∞`): if `Ω` is open, star-convex at `x₀`, contains `B(x₀, r₀)`, and lies inside
`B(x₀, R)` (`0 < r₀ ≤ R`), then
`‖u - ⨍_Ω u‖_{Lᵖ(Ω)} ≤ starConvexPoincareConst n r₀ R * ‖Du‖_{Lᵖ(Ω)}`. -/
theorem eLpNorm_sub_setAverage_le_of_starConvex_of_ball
    {Ω : Set E} (hΩ : IsOpen Ω) {x₀ : E} (hstar : StarConvex ℝ x₀ Ω)
    {r₀ R : ℝ} (hr₀ : 0 < r₀) (hr₀R : r₀ ≤ R) (hB₀ : ball x₀ r₀ ⊆ Ω) (hΩR : Ω ⊆ ball x₀ R)
    {u : E → F} (hu : ContDiffOn ℝ 1 u Ω) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) :
    eLpNorm (fun x ↦ u x - ⨍ y in Ω, u y ∂μ) p (μ.restrict Ω) ≤
      ENNReal.ofReal (starConvexPoincareConst (finrank ℝ E) r₀ R) *
        eLpNorm (fderiv ℝ u) p (μ.restrict Ω) := by
  set n : ℕ := finrank ℝ E
  set t₀ : ℝ := r₀ / R
  set m₀ : F := ⨍ y in ball x₀ r₀, u y ∂μ
  have hR : 0 < R := hr₀.trans_le hr₀R
  have hΩ_fin : μ Ω < ∞ := (measure_mono hΩR).trans_lt measure_ball_lt_top
  have h1 := eLpNorm_sub_homothety_le_of_starConvex (μ := μ) hΩ hstar hr₀ hr₀R hΩR hu hp hp'
  have h2 := eLpNorm_homothety_sub_ballAverage_le_of_starConvex (μ := μ) hΩ hr₀ hr₀R hB₀ hΩR hu hp
    hp'
  have hsplit : (fun x ↦ u x - m₀) =
      (fun x ↦ u x - u (x₀ + t₀ • (x - x₀))) + fun x ↦ u (x₀ + t₀ • (x - x₀)) - m₀ := by
    ext x
    simp only [Pi.add_apply, sub_add_sub_cancel]
  have hm₀ : eLpNorm (fun x ↦ u x - m₀) p (μ.restrict Ω) ≤
      ENNReal.ofReal ((R / r₀) ^ n * ((R - r₀) + 2 ^ (n + 1) * r₀)) *
        eLpNorm (fderiv ℝ u) p (μ.restrict Ω) := by
    calc eLpNorm (fun x ↦ u x - m₀) p (μ.restrict Ω)
        ≤ eLpNorm (fun x ↦ u x - u (x₀ + t₀ • (x - x₀))) p (μ.restrict Ω) +
            eLpNorm (fun x ↦ u (x₀ + t₀ • (x - x₀)) - m₀) p (μ.restrict Ω) := by
          rw [hsplit]
          exact eLpNorm_add_le hp
      _ ≤ ENNReal.ofReal ((R / r₀) ^ n * (R - r₀)) * eLpNorm (fderiv ℝ u) p (μ.restrict Ω) +
            ENNReal.ofReal ((R / r₀) ^ n * (2 ^ (n + 1) * r₀)) *
              eLpNorm (fderiv ℝ u) p (μ.restrict Ω) := add_le_add h1 h2
      _ = _ := by
          rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_add]
  have hmean :=
    TauCeti.eLpNorm_sub_setAverage_le (μ := μ) (f := u) hΩ_fin.ne hp m₀
  calc eLpNorm (fun x ↦ u x - ⨍ y in Ω, u y ∂μ) p (μ.restrict Ω)
      ≤ 2 * eLpNorm (fun x ↦ u x - m₀) p (μ.restrict Ω) := hmean
    _ ≤ 2 * (ENNReal.ofReal ((R / r₀) ^ n * ((R - r₀) + 2 ^ (n + 1) * r₀)) *
          eLpNorm (fderiv ℝ u) p (μ.restrict Ω)) := by gcongr
    _ = ENNReal.ofReal (starConvexPoincareConst n r₀ R) *
          eLpNorm (fderiv ℝ u) p (μ.restrict Ω) := by
        have hconst :
            (2 : ℝ≥0∞) * ENNReal.ofReal ((R / r₀) ^ n * ((R - r₀) + 2 ^ (n + 1) * r₀)) =
              ENNReal.ofReal (starConvexPoincareConst n r₀ R) := by
          rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num),
            starConvexPoincareConst_def]
          congr 1
          norm_num [mul_assoc]
        rw [← mul_assoc, hconst]

/-- **Explicit-constant star-shaped Poincaré–Wirtinger inequality for `C¹` functions** in `∫⁻`
form (`1 ≤ p`). -/
theorem lintegral_enorm_sub_setAverage_rpow_le_of_starConvex_of_ball
    {Ω : Set E} (hΩ : IsOpen Ω) {x₀ : E} (hstar : StarConvex ℝ x₀ Ω)
    {r₀ R : ℝ} (hr₀ : 0 < r₀) (hr₀R : r₀ ≤ R) (hB₀ : ball x₀ r₀ ⊆ Ω) (hΩR : Ω ⊆ ball x₀ R)
    {u : E → F} (hu : ContDiffOn ℝ 1 u Ω) {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ x in Ω, ‖u x - ⨍ y in Ω, u y ∂μ‖ₑ ^ p ∂μ ≤
      ENNReal.ofReal (starConvexPoincareConst (finrank ℝ E) r₀ R ^ p) *
        ∫⁻ y in Ω, ‖fderiv ℝ u y‖ₑ ^ p ∂μ := by
  set q : ℝ≥0∞ := ENNReal.ofReal p
  have hq1 : 1 ≤ q := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hqtop : q ≠ ∞ := ENNReal.ofReal_ne_top
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hq_toReal : q.toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have hC0 : 0 ≤ starConvexPoincareConst (finrank ℝ E) r₀ R :=
    starConvexPoincareConst_nonneg hr₀ hr₀R
  have hum : AEStronglyMeasurable (fun x ↦ u x - ⨍ y in Ω, u y ∂μ) (μ.restrict Ω) :=
    (hu.continuousOn.aestronglyMeasurable hΩ.measurableSet).sub aestronglyMeasurable_const
  have hDm : AEStronglyMeasurable (fderiv ℝ u) (μ.restrict Ω) :=
    (hu.continuousOn_fderiv_of_isOpen hΩ le_rfl).aestronglyMeasurable hΩ.measurableSet
  have h_eLp := ENNReal.rpow_le_rpow
    (eLpNorm_sub_setAverage_le_of_starConvex_of_ball (μ := μ) hΩ hstar hr₀ hr₀R hB₀ hΩR hu
      hq1 hqtop)
    hp_pos.le
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop hum,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop hDm, hq_toReal,
    ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
    ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at h_eLp
  rwa [← ENNReal.ofReal_rpow_of_nonneg hC0 hp_pos.le]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Extract inner and outer concentric balls `ball x₀ r₀ ⊆ Ω ⊆ ball x₀ R` with `0 < r₀ ≤ R`
for a bounded open set `Ω` containing `x₀`. -/
private lemma exists_ball_subset_and_subset_ball {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {x₀ : E} (hx₀ : x₀ ∈ Ω) :
    ∃ r₀ R : ℝ, 0 < r₀ ∧ r₀ ≤ R ∧ ball x₀ r₀ ⊆ Ω ∧ Ω ⊆ ball x₀ R := by
  obtain ⟨r₀, hr₀, hB₀⟩ := Metric.isOpen_iff.1 hΩ x₀ hx₀
  obtain ⟨R₀, hΩR₀⟩ := hb.subset_ball x₀
  refine ⟨r₀, max R₀ r₀, hr₀, le_max_right _ _, hB₀,
    hΩR₀.trans (ball_subset_ball (le_max_left _ _))⟩

/-- **The Poincaré–Wirtinger inequality for `C¹` functions on a bounded open star-convex domain**,
in `Lᵖ` norm (`1 ≤ p < ∞`). The constant depends only on the domain `Ω`, the star center `x₀`, and
the ambient space `E`. -/
theorem eLpNorm_sub_setAverage_le_of_starConvex
    {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {x₀ : E} (hx₀ : x₀ ∈ Ω)
    (hstar : StarConvex ℝ x₀ Ω) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : E → F}, ContDiffOn ℝ 1 u Ω →
      eLpNorm (fun x ↦ u x - ⨍ y in Ω, u y ∂μ) p (μ.restrict Ω) ≤
        ENNReal.ofReal C * eLpNorm (fderiv ℝ u) p (μ.restrict Ω) := by
  obtain ⟨r₀, R, hr₀, hr₀R, hB₀, hΩR⟩ := exists_ball_subset_and_subset_ball hΩ hb hx₀
  exact ⟨starConvexPoincareConst (finrank ℝ E) r₀ R,
    starConvexPoincareConst_nonneg hr₀ hr₀R, fun hu ↦
      eLpNorm_sub_setAverage_le_of_starConvex_of_ball hΩ hstar hr₀ hr₀R hB₀ hΩR hu hp hp'⟩

/-- **The Poincaré–Wirtinger inequality for `C¹` functions on a bounded open star-convex domain**,
in `∫⁻` form (`1 ≤ p`). -/
theorem lintegral_enorm_sub_setAverage_rpow_le_of_starConvex
    {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {x₀ : E} (hx₀ : x₀ ∈ Ω)
    (hstar : StarConvex ℝ x₀ Ω) {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : E → F}, ContDiffOn ℝ 1 u Ω →
      ∫⁻ x in Ω, ‖u x - ⨍ y in Ω, u y ∂μ‖ₑ ^ p ∂μ ≤
        ENNReal.ofReal (C ^ p) * ∫⁻ y in Ω, ‖fderiv ℝ u y‖ₑ ^ p ∂μ := by
  obtain ⟨r₀, R, hr₀, hr₀R, hB₀, hΩR⟩ := exists_ball_subset_and_subset_ball hΩ hb hx₀
  exact ⟨starConvexPoincareConst (finrank ℝ E) r₀ R,
    starConvexPoincareConst_nonneg hr₀ hr₀R, fun hu ↦
      lintegral_enorm_sub_setAverage_rpow_le_of_starConvex_of_ball hΩ hstar hr₀ hr₀R hB₀ hΩR hu hp⟩

end StarConvexC1

/-! ### Section 3: Extension to `W^{1,p}(Ω)` and Convex Domains -/

section StarConvexW1p

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Explicit-constant Poincaré–Wirtinger inequality on `W^{1,p}(Ω)` for a star-convex domain**:
if `Ω` is star-convex about `x₀`, contains `B(x₀, r₀)`, and lies inside `B(x₀, R)` (`0 < r₀ ≤ R`),
then for `1 ≤ p < ∞`, every `u ∈ W^{1,p}(Ω)` satisfies
`‖u - ⨍_Ω u‖_{Lᵖ(Ω)} ≤ starConvexPoincareConst n r₀ R * ‖∇u‖_{Lᵖ(Ω)}`. -/
theorem eLpNorm_value_sub_setAverage_le_of_starConvex_of_ball
    {x₀ : E} (hstar : StarConvex ℝ x₀ (Ω : Set E)) {r₀ R : ℝ} (hr₀ : 0 < r₀) (hr₀R : r₀ ≤ R)
    (hB₀ : ball x₀ r₀ ⊆ (Ω : Set E)) (hΩR : (Ω : Set E) ⊆ ball x₀ R) (hp : p ≠ ∞)
    (u : W1p μ Ω p) :
    eLpNorm (fun x ↦ W1p.value u x - ⨍ y in (Ω : Set E), W1p.value u y ∂μ) p (μ.restrict Ω) ≤
      ENNReal.ofReal (starConvexPoincareConst (finrank ℝ E) r₀ R) * ‖W1p.gradient u‖ₑ := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  set C₀ : ℝ := starConvexPoincareConst (finrank ℝ E) r₀ R
  have hC₀ : 0 ≤ C₀ := starConvexPoincareConst_nonneg hr₀ hr₀R
  set C : ℝ≥0 := ⟨C₀, hC₀⟩
  have hC_coe : (C : ℝ≥0∞) = ENNReal.ofReal C₀ := by
    rw [ENNReal.ofReal_eq_coe_nnreal hC₀]
    rfl
  rw [← hC_coe]
  refine closure_minimal (fun (w : Wkp μ Ω p 1) hw ↦ ?_)
    (W1p.isClosed_setOf_eLpNorm_value_sub_setAverage_le subset_rfl p C)
    (Wkp.dense_contDiffOn_representatives hp 1 u)
  obtain ⟨f, hf, hwf⟩ := hw
  rw [Wkp.value_one] at hwf
  have hf1 : ContDiffOn ℝ 1 f Ω := hf.of_le (by simp)
  have hfy : ∀ y ∈ (Ω : Set E), DifferentiableAt ℝ f y := fun y hy ↦
    (hf1.differentiableOn one_ne_zero y hy).differentiableAt (Ω.isOpen.mem_nhds hy)
  have hcont : ContinuousOn (fderiv ℝ f) Ω :=
    hf1.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl
  have hgrad : ∀ᵐ y ∂μ.restrict Ω, innerSL ℝ (W1p.gradient w y) = fderiv ℝ f y :=
    ((W1p.hasWeakFDerivOn w).congr_ae hwf).ae_eq_fderiv
      (hcont.locallyIntegrableOn Ω.isOpen.measurableSet) hfy
  have havg : ⨍ y in (Ω : Set E), W1p.value w y ∂μ = ⨍ y in (Ω : Set E), f y ∂μ :=
    average_congr hwf
  have hvalue : eLpNorm (fun x ↦ W1p.value w x - ⨍ y in (Ω : Set E), W1p.value w y ∂μ) p
        (μ.restrict Ω) =
      eLpNorm (fun x ↦ f x - ⨍ y in (Ω : Set E), f y ∂μ) p (μ.restrict Ω) := by
    rw [havg]
    exact eLpNorm_congr_ae (hwf.mono fun x hx ↦ by simp only [hx])
  have hgradient : ‖W1p.gradient w‖ₑ = eLpNorm (fderiv ℝ f) p (μ.restrict Ω) := by
    rw [MeasureTheory.Lp.eNorm_def]
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _)
      (hcont.aestronglyMeasurable Ω.isOpen.measurableSet) ?_
    filter_upwards [hgrad] with y hy
    rw [← hy, innerSL_apply_norm]
  have key := eLpNorm_sub_setAverage_le_of_starConvex_of_ball (μ := μ)
    Ω.isOpen hstar hr₀ hr₀R hB₀ hΩR hf1 hp1 hp
  change eLpNorm (fun x ↦ W1p.value w x - ⨍ y in (Ω : Set E), W1p.value w y ∂μ) p
      (μ.restrict Ω) ≤ (C : ℝ≥0∞) * ‖W1p.gradient w‖ₑ
  rw [hvalue, hgradient, hC_coe]
  exact key

/-- **The Poincaré–Wirtinger inequality on `W^{1,p}(Ω)` for a bounded open star-convex domain**
(`1 ≤ p < ∞`). -/
theorem eLpNorm_value_sub_setAverage_le_of_starConvex
    (hb : Bornology.IsBounded (Ω : Set E)) {x₀ : E} (hx₀ : x₀ ∈ (Ω : Set E))
    (hstar : StarConvex ℝ x₀ (Ω : Set E)) (hp : p ≠ ∞) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : W1p μ Ω p,
      eLpNorm (fun x ↦ W1p.value u x - ⨍ y in (Ω : Set E), W1p.value u y ∂μ) p
          (μ.restrict Ω) ≤
        ENNReal.ofReal C * ‖W1p.gradient u‖ₑ := by
  obtain ⟨r₀, R, hr₀, hr₀R, hB₀, hΩR⟩ := exists_ball_subset_and_subset_ball Ω.isOpen hb hx₀
  exact ⟨starConvexPoincareConst (finrank ℝ E) r₀ R,
    starConvexPoincareConst_nonneg hr₀ hr₀R, fun u ↦
      eLpNorm_value_sub_setAverage_le_of_starConvex_of_ball hstar hr₀ hr₀R hB₀ hΩR hp u⟩

/-- **Bounded open star-convex domains are Poincaré domains** for every finite `1 ≤ p < ∞`. -/
theorem isPoincareDomain_of_starConvex
    (hb : Bornology.IsBounded (Ω : Set E)) {x₀ : E} (hx₀ : x₀ ∈ (Ω : Set E))
    (hstar : StarConvex ℝ x₀ (Ω : Set E)) (hp : p ≠ ∞) :
    IsPoincareDomain μ Ω p :=
  eLpNorm_value_sub_setAverage_le_of_starConvex hb hx₀ hstar hp

/-- **Bounded open convex domains are Poincaré domains** for every finite `1 ≤ p < ∞`
(even when empty, since `μ ∅ = 0`). -/
theorem isPoincareDomain_of_convex
    (hconv : Convex ℝ (Ω : Set E)) (hb : Bornology.IsBounded (Ω : Set E)) (hp : p ≠ ∞) :
    IsPoincareDomain μ Ω p := by
  rcases (Ω : Set E).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
  · exact isPoincareDomain_of_measure_eq_zero (by simp [hemp]) p
  · exact isPoincareDomain_of_starConvex hb hx₀ (hconv.starConvex hx₀) hp

/-- **Euclidean open balls are Poincaré domains** for every finite `1 ≤ p < ∞`. -/
theorem isPoincareDomain_of_eq_ball {c : E} {R : ℝ}
    (hΩ : (Ω : Set E) = ball c R) (hp : p ≠ ∞) :
    IsPoincareDomain μ Ω p :=
  isPoincareDomain_of_convex (hΩ ▸ convex_ball c R) (hΩ ▸ isBounded_ball) hp

end StarConvexW1p

/-! ### Section 4: Positive and Negative Witnesses -/

section Witnesses

/-- **Positive witness**: the open unit ball in any finite-dimensional real inner product space is a
Poincaré domain for every `1 ≤ p < ∞`. -/
theorem isPoincareDomain_unitBall {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    IsPoincareDomain μ ⟨ball (0 : E) 1, isOpen_ball⟩ p :=
  isPoincareDomain_of_eq_ball rfl hp

/-- Open quadratic planar cusp `(0, 1) × {y | |y| < x²}` in `ℝ²`, a bounded open domain that fails
both convexity and Lipschitz regularity at the origin yet is star-convex at `(3/4, 0)`. -/
def quadraticCuspDomain : Opens (EuclideanSpace ℝ (Fin 2)) where
  carrier := {q : EuclideanSpace ℝ (Fin 2) | 0 < q 0 ∧ q 0 < 1 ∧ |q 1| < q 0 ^ 2}
  is_open' := by
    have h1 : IsOpen {q : EuclideanSpace ℝ (Fin 2) | (0 : ℝ) < q 0} :=
      isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
    have h2 : IsOpen {q : EuclideanSpace ℝ (Fin 2) | q 0 < (1 : ℝ)} :=
      isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous continuous_const
    have h3 : IsOpen {q : EuclideanSpace ℝ (Fin 2) | |q 1| < q 0 ^ 2} :=
      isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.abs
        ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.pow 2)
    simpa only [ofPred_and] using h1.inter (h2.inter h3)

private lemma quadraticCuspDomain_center_mem :
    (!₂[(3 / 4 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈
      (quadraticCuspDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
  simp only [quadraticCuspDomain, Opens.coe_mk, mem_ofPred_eq, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, abs_zero]
  norm_num

private lemma quadraticCuspDomain_isBounded :
    Bornology.IsBounded (quadraticCuspDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine isBounded_iff_forall_norm_le.2 ⟨2, fun q hq ↦ ?_⟩
  rcases hq with ⟨hq0, hq01, hq1⟩
  have hq0_sq : q 0 ^ 2 ≤ 1 := by nlinarith [hq0, hq01]
  have hq1_sq : q 1 ^ 2 ≤ 1 := by
    have hq1_abs : |q 1| ≤ 1 := hq1.le.trans hq0_sq
    rw [← sq_abs (q 1)]
    nlinarith [abs_nonneg (q 1)]
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin 2, ‖q i‖ ^ 2 ≤ 2 ^ 2 := by
    rw [Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    linarith
  calc √(∑ i : Fin 2, ‖q i‖ ^ 2) ≤ √(2 ^ 2) := Real.sqrt_le_sqrt hsum
    _ = 2 := Real.sqrt_sq (by norm_num)

/-- The quadratic planar cusp `MeasureTheory.quadraticCuspDomain` is star-convex
about `(3/4, 0)`. -/
theorem starConvex_quadraticCuspDomain :
    StarConvex ℝ (!₂[(3 / 4 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))
      (quadraticCuspDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro q hq a b ha hb hab
  rcases hq with ⟨hq0, hq01, hq1⟩
  have ha_eq : a = 1 - b := by linarith
  subst ha_eq
  simp only [quadraticCuspDomain, Opens.coe_mk, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    mul_zero, zero_add] at ⊢
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  rw [abs_mul, abs_of_nonneg hb]
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp
  · have hstrict : b * |q 1| < b * q 0 ^ 2 := mul_lt_mul_of_pos_left hq1 hb_pos
    have hpoly : b * q 0 ^ 2 ≤ ((1 - b) * (3 / 4) + b * q 0) ^ 2 := by
      have hfactor : ((1 - b) * (3 / 4) + b * q 0) ^ 2 - b * q 0 ^ 2 =
          (1 - b) * ((9 / 16) * (1 - b) + b * q 0 * (3 / 2 - q 0)) := by ring
      have hnonneg : 0 ≤ (1 - b) * ((9 / 16) * (1 - b) + b * q 0 * (3 / 2 - q 0)) := by
        refine mul_nonneg ha (add_nonneg (mul_nonneg (by norm_num) ha) ?_)
        exact mul_nonneg (mul_nonneg hb_pos.le hq0.le) (by linarith)
      linarith
    exact hstrict.trans_le hpoly

/-- The quadratic planar cusp `MeasureTheory.quadraticCuspDomain` is not convex. -/
theorem not_convex_quadraticCuspDomain :
    ¬ Convex ℝ (quadraticCuspDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hconv
  have hp1 : (!₂[(1 / 4 : ℝ), 1 / 20] : EuclideanSpace ℝ (Fin 2)) ∈
      (quadraticCuspDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
    simp only [quadraticCuspDomain, Opens.coe_mk, mem_ofPred_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hp2 : (!₂[(3 / 4 : ℝ), 1 / 2] : EuclideanSpace ℝ (Fin 2)) ∈
      (quadraticCuspDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
    simp only [quadraticCuspDomain, Opens.coe_mk, mem_ofPred_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hmid := hconv hp1 hp2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  simp only [quadraticCuspDomain, Opens.coe_mk, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hmid
  norm_num at hmid

/-- **Non-convex non-Lipschitz positive witness**: `MeasureTheory.quadraticCuspDomain`
is a Poincaré domain for every `1 ≤ p < ∞`. -/
theorem isPoincareDomain_quadraticCuspDomain (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    IsPoincareDomain volume quadraticCuspDomain p :=
  isPoincareDomain_of_starConvex quadraticCuspDomain_isBounded quadraticCuspDomain_center_mem
    starConvex_quadraticCuspDomain hp

/-- **Negative witness 1 (unbounded domain)**: the whole space `(⊤ : Opens E)` in any nontrivial
finite-dimensional real inner product space is not a Poincaré domain for any `1 ≤ p ≤ ∞`. -/
theorem not_isPoincareDomain_top {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ¬ IsPoincareDomain μ (⊤ : Opens E) p := by
  rintro ⟨C, hC0, hC⟩
  have : NoncompactSpace E := NormedSpace.noncompactSpace ℝ E
  have huniv : μ ((⊤ : Opens E) : Set E) = ∞ := by
    rw [Opens.coe_top]
    exact measure_univ_of_isAddLeftInvariant μ
  let b : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  let ψ : 𝓓((⊤ : Opens E), ℝ) := ⟨b, b.contDiff, b.hasCompactSupport, subset_univ _⟩
  have hψ_pos : 0 < ‖testFunctionLp (mu := μ) p ψ‖ := by
    rw [norm_pos_iff]
    intro hzero
    have hzeroTest : testFunctionLp (mu := μ) (Omega := (⊤ : Opens E)) p
        (0 : 𝓓((⊤ : Opens E), ℝ)) = 0 := by
      apply Lp.ext
      filter_upwards [testFunctionLp_apply_ae (mu := μ) p (0 : 𝓓((⊤ : Opens E), ℝ)),
        Lp.coeFn_zero ℝ p (μ.restrict (⊤ : Opens E))] with x hx1 hx2
      exact hx1.trans hx2.symm
    have hψ0 : ψ = 0 := testFunctionLp_injective p (hzero.trans hzeroTest.symm)
    have hb0 : (b : E → ℝ) 0 = 0 := congrArg (fun q : 𝓓((⊤ : Opens E), ℝ) ↦ q 0) hψ0
    have hb1 : (b : E → ℝ) 0 = 1 :=
      b.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (by rw [norm_zero]; exact one_pos.le))
    linarith
  set A : ℝ := ‖testFunctionLp (mu := μ) p ψ‖
  set B : ℝ := ‖gradientTestFunctionLp (mu := μ) p ψ‖
  set r : ℝ := (C * B + 1) / A
  have hr : 0 < r := div_pos (by positivity) hψ_pos
  have htop : MapsTo (fun x : E ↦ r • x) (⊤ : Opens E) (⊤ : Opens E) := fun _ _ ↦ trivial
  set ψr : 𝓓((⊤ : Opens E), ℝ) := dilateTestFunction hr.ne' htop ψ
  set ur : W1p μ (⊤ : Opens E) p := W1p.ofTestFunctionₗ μ ⊤ p ψr
  have havg0 : ⨍ y in ((⊤ : Opens E) : Set E), W1p.value ur y ∂μ = 0 := by
    rw [setAverage_eq, measureReal_def, huniv, ENNReal.toReal_top, inv_zero, zero_smul]
  have hineq := hC ur
  rw [havg0] at hineq
  simp_rw [sub_zero] at hineq
  rw [← MeasureTheory.Lp.eNorm_def, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hC0] at hineq
  have hineqR : ‖W1p.value ur‖ ≤ C * ‖W1p.gradient ur‖ :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hineq
  have hval : ‖W1p.value ur‖ = r ^ ((finrank ℝ E : ℝ) / p.toReal) * A := by
    rw [W1p.value_ofTestFunctionₗ, testFunctionLp_dilateTestFunction hr, norm_smul,
      Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hr _), LinearIsometryEquiv.norm_map]
  have hgrad : ‖W1p.gradient ur‖ = r ^ ((finrank ℝ E : ℝ) / p.toReal - 1) * B := by
    rw [W1p.gradient_ofTestFunctionₗ, gradientTestFunctionLp_dilateTestFunction hr, norm_smul,
      Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hr _), LinearIsometryEquiv.norm_map]
  rw [hval, hgrad] at hineqR
  set α : ℝ := (finrank ℝ E : ℝ) / p.toReal
  have hsplit : r ^ α = r * r ^ (α - 1) := by
    have hadd := Real.rpow_add hr 1 (α - 1)
    rw [show (1 : ℝ) + (α - 1) = α by ring, Real.rpow_one] at hadd
    exact hadd
  have hpos_pow : 0 < r ^ (α - 1) := Real.rpow_pos_of_pos hr _
  have hmul : r * A * r ^ (α - 1) ≤ (C * B) * r ^ (α - 1) := by
    calc r * A * r ^ (α - 1) = r ^ α * A := by rw [hsplit]; ring
      _ ≤ C * (r ^ (α - 1) * B) := hineqR
      _ = (C * B) * r ^ (α - 1) := by ring
  have hcontra : r * A ≤ C * B := le_of_mul_le_mul_right hmul hpos_pow
  have hrA : r * A = C * B + 1 := div_mul_cancel₀ _ hψ_pos.ne'
  linarith

/-- Disconnected bounded open domain `(0, 1) ∪ (2, 3)` in `ℝ`. -/
def disconnectedIntervals : Opens ℝ :=
  ⟨Ioo (0 : ℝ) 1 ∪ Ioo 2 3, isOpen_Ioo.union isOpen_Ioo⟩

/-- **Negative witness 2 (disconnected bounded open domain)**: `(0, 1) ∪ (2, 3)` is bounded and
open in `ℝ` yet fails to be a Poincaré domain for every `1 ≤ p ≤ ∞`. -/
theorem not_isPoincareDomain_disconnectedIntervals (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ¬ IsPoincareDomain volume disconnectedIntervals p := by
  rintro ⟨C, -, hC⟩
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  set Ω := disconnectedIntervals
  let f : ℝ → ℝ := fun x ↦ if x < (3 / 2 : ℝ) then 1 else 0
  have hf_cd : ContDiffOn ℝ 1 f (Ω : Set ℝ) := by
    intro x hx
    rcases hx with hx1 | hx2
    · have hev : f =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
        filter_upwards [isOpen_Ioo.mem_nhds hx1] with y hy
        simp [f, show y < (3 / 2 : ℝ) by linarith [hy.2]]
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
    · have hev : f =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [isOpen_Ioo.mem_nhds hx2] with y hy
        simp [f, show ¬ y < (3 / 2 : ℝ) by linarith [hy.1]]
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
  have hgrad_zero : ∀ x ∈ (Ω : Set ℝ), ∇ f x = 0 := by
    intro x hx
    have hfd : fderiv ℝ f x = 0 := by
      rcases hx with hx1 | hx2
      · have hev : f =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
          filter_upwards [isOpen_Ioo.mem_nhds hx1] with y hy
          simp [f, show y < (3 / 2 : ℝ) by linarith [hy.2]]
        rw [hev.fderiv_eq]
        exact fderiv_const_apply (1 : ℝ)
      · have hev : f =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
          filter_upwards [isOpen_Ioo.mem_nhds hx2] with y hy
          simp [f, show ¬ y < (3 / 2 : ℝ) by linarith [hy.1]]
        rw [hev.fderiv_eq]
        exact fderiv_const_apply (0 : ℝ)
    rw [gradient_eq_zero_iff.2 hfd]
  have hΩ_sub : (Ω : Set ℝ) ⊆ Ioo 0 3 := by
    rintro x (⟨h0, h1⟩ | ⟨h2, h3⟩) <;> exact ⟨by linarith, by linarith⟩
  have hΩ_fin : volume (Ω : Set ℝ) < ∞ :=
    (measure_mono hΩ_sub).trans_lt (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
  have : IsFiniteMeasure (volume.restrict (Ω : Set ℝ)) := isFiniteMeasure_restrict.2 hΩ_fin.ne
  have hf_mem : MemLp f p (volume.restrict (Ω : Set ℝ)) :=
    MemLp.of_bound (hf_cd.continuousOn.aestronglyMeasurable Ω.isOpen.measurableSet) 1
      (Eventually.of_forall fun x ↦ by
        dsimp only [f]
        split_ifs <;> simp)
  have hgrad_mem : MemLp (∇ f) p (volume.restrict (Ω : Set ℝ)) := by
    refine (MemLp.zero (p := p) (μ := volume.restrict (Ω : Set ℝ))).ae_eq ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    exact (hgrad_zero x hx).symm
  obtain ⟨u, hu_val, hu_grad⟩ :=
    W1p.exists_value_gradient_ae_eq_of_contDiffOn (mu := volume) hf_cd hf_mem hgrad_mem
  have hu_grad0 : W1p.gradient u = 0 := by
    apply Lp.ext
    filter_upwards [hu_grad, ae_restrict_mem Ω.isOpen.measurableSet,
      Lp.coeFn_zero ℝ p (volume.restrict (Ω : Set ℝ))] with x hxg hx hx0
    rw [hxg, hgrad_zero x hx, hx0]
    rfl
  have hineq := hC u
  rw [hu_grad0, eNorm_zero, mul_zero, nonpos_iff_eq_zero] at hineq
  set m : ℝ := ⨍ y in (Ω : Set ℝ), W1p.value u y ∂volume
  have hae_const : (W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Ω : Set ℝ)] fun _ ↦ m := by
    filter_upwards [(eLpNorm_eq_zero_iff hp0).1 hineq] with x hx
    exact sub_eq_zero.1 hx
  have hm_f : (fun _ : ℝ ↦ m) =ᵐ[volume.restrict (Ω : Set ℝ)] f := hae_const.symm.trans hu_val
  have hae1 : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), (1 : ℝ) = m := by
    have hres := ae_restrict_of_ae_restrict_of_subset
      (subset_union_left : Ioo (0 : ℝ) 1 ⊆ (Ω : Set ℝ)) hm_f
    filter_upwards [hres, ae_restrict_mem measurableSet_Ioo] with x hx hx1
    have hfx : f x = 1 := ite_eq_left (by linarith [hx1.2])
    linarith
  have hae2 : ∀ᵐ x ∂volume.restrict (Ioo (2 : ℝ) 3), (0 : ℝ) = m := by
    have hres := ae_restrict_of_ae_restrict_of_subset
      (subset_union_right : Ioo (2 : ℝ) 3 ⊆ (Ω : Set ℝ)) hm_f
    filter_upwards [hres, ae_restrict_mem measurableSet_Ioo] with x hx hx2
    have hfx : f x = 0 := ite_eq_right (by linarith [hx2.1])
    linarith
  have hm1 : (1 : ℝ) = m := by
    have : NeZero (volume.restrict (Ioo (0 : ℝ) 1)) :=
      ⟨by simp [Measure.restrict_eq_zero]⟩
    exact hae1.exists.choose_spec
  have hm0 : (0 : ℝ) = m := by
    have : NeZero (volume.restrict (Ioo (2 : ℝ) 3)) :=
      ⟨by simp [Measure.restrict_eq_zero]; norm_num⟩
    exact hae2.exists.choose_spec
  linarith

end Witnesses

end MeasureTheory

end
