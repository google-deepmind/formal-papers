module

public import PaperLib.Analysis.Normed.BestApproximation
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

import PaperLib.Geometry.Euclidean.MedialAxis
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Compactness.Compact
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Motzkin's Theorem and Differentiability of Chebyshev Projections

This module proves Motzkin's characterization of Chebyshev sets in finite-dimensional real inner
product spaces, Zarantonello's directional derivative formula for the metric projection onto a
Chebyshev set, and the global differentiability characterization of Chebyshev and metric
projections as projections onto nonempty affine subspaces.

## Main results

* `NormedSpace.IsChebyshev.continuous_chebyshevProj`: the Chebyshev projection onto any Chebyshev
  subset of a proper normed space is continuous.
* `NormedSpace.IsChebyshev.convex`: **Motzkin's theorem**, proved via Klee's expanding-ball
  argument and Brouwer's fixed-point theorem (`TauCeti.brouwerFixedPoint_closedBall`): every
  Chebyshev subset of a finite-dimensional real inner product space is convex.
* `NormedSpace.chebyshevProj_eq_metricProj`: in a finite-dimensional real inner product space,
  `NormedSpace.chebyshevProj` agrees pointwise with `Optimization.metricProj`.
* `NormedSpace.hasDerivWithinAt_chebyshevProj_tangentCone`: **Zarantonello's directional
  derivative formula**: at every `c ∈ s`, the right-hand directional derivative of
  `t ↦ chebyshevProj hs (c + t • h)` at `0` equals the metric projection of `h` onto the
  Bouligand tangent cone `Optimization.bouligandTangentCone s c`.
* `NormedSpace.contDiff_chebyshevProj_of_affineSubspace`: the Chebyshev projection onto a
  nonempty affine subspace of a finite-dimensional real inner product space is smooth (`C^∞`).
* `NormedSpace.differentiable_chebyshevProj_iff_isAffine` and
  `NormedSpace.differentiable_metricProj_iff_isAffine`: the Chebyshev (or metric) projection onto
  a Chebyshev (equivalently nonempty closed convex) subset of a finite-dimensional real inner
  product space is globally differentiable if and only if the subset is an affine subspace.
* `NormedSpace.differentiable_chebyshevProj_euclideanFstAxisSubmodule`,
  `NormedSpace.isChebyshev_Icc_zero_one`, and
  `NormedSpace.not_differentiable_chebyshevProj_Icc_zero_one`: concrete positive and negative
  witnesses.

All results are proved under standard Lean axioms.

## References

* Emanuele Zangrando, Sara Venturini, Francesco Rinaldi, Francesco Tudisco, *Constrained
  Variable Projection for Structured Problems*, arXiv:2606.23939 (2026) (source licensed under
  CC BY 4.0).
-/

open Filter Metric Set Topology
open scoped RealInnerProductSpace Pointwise

public section

namespace NormedSpace

section Continuity

private theorem metricProjSet_eq_metric {E : Type*} [NormedAddCommGroup E] (s : Set E) (x : E) :
    NormedSpace.metricProjSet s x = Metric.metricProjSet s x := by
  ext y
  rw [NormedSpace.mem_metricProjSet_iff, Metric.mem_metricProjSet_iff_dist_eq_infDist]

/-- The Chebyshev metric projection onto a Chebyshev subset of a proper normed space is
continuous. -/
theorem IsChebyshev.continuous_chebyshevProj {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {s : Set E} (hs : IsChebyshev s) : Continuous (chebyshevProj hs) := by
  have hne : s.Nonempty := hs.isProximinal.nonempty
  have hcl : IsClosed s := hs.isClosed
  have hunp : ∀ x : E, x ∈ Metric.unpSet s := by
    intro x
    rw [Metric.mem_unpSet_iff, Metric.hasUniqueNearestPoint_iff, ← metricProjSet_eq_metric]
    exact (isChebyshev_def s).mp hs x
  have heq : chebyshevProj hs = Metric.nearestPointProj s := by
    funext x
    exact Metric.eq_nearestPointProj_of_mem_unpSet (hunp x) <| by
      rw [← metricProjSet_eq_metric]
      exact chebyshevProj_mem_metricProjSet hs x
  rw [heq]
  exact continuous_iff_continuousAt.mpr fun x ↦
    Metric.continuousAt_nearestPointProj hne hcl (hunp x)

end Continuity

section Motzkin

private theorem exists_expanding_fixedPt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {s : Set E} (hs : IsChebyshev s)
    {y : E} (hy : 0 < Metric.infDist y s) :
    ∃ z : E, ‖z - y‖ = Metric.infDist y s / 2 ∧
      Metric.infDist y s + Metric.infDist y s / 2 ≤ Metric.infDist z s := by
  set r : ℝ := Metric.infDist y s
  set ρ : ℝ := r / 2
  have hρ : 0 < ρ := half_pos hy
  have hlower : ∀ z ∈ Metric.closedBall y ρ, ρ ≤ ‖z - chebyshevProj hs z‖ := by
    intro z hz
    have hzy : ‖y - z‖ ≤ ρ := by
      rw [← dist_eq_norm, dist_comm]
      exact Metric.mem_closedBall.mp hz
    have hyp : r ≤ ‖y - chebyshevProj hs z‖ := by
      rw [← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem (chebyshevProj_mem hs z)
    have htri : ‖y - chebyshevProj hs z‖ ≤ ‖y - z‖ + ‖z - chebyshevProj hs z‖ :=
      norm_sub_le_norm_sub_add_norm_sub y z (chebyshevProj hs z)
    have hρ_def : ρ = r / 2 := rfl
    linarith
  let F : E → E := fun z ↦ y + (ρ / ‖z - chebyshevProj hs z‖) • (z - chebyshevProj hs z)
  have hF_mem : ∀ z ∈ Metric.closedBall y ρ, F z ∈ Metric.closedBall y ρ := by
    intro z hz
    have hpos : 0 < ‖z - chebyshevProj hs z‖ := lt_of_lt_of_le hρ (hlower z hz)
    rw [Metric.mem_closedBall, dist_eq_norm]
    simp only [F, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    rw [abs_of_pos (div_pos hρ hpos), div_mul_cancel₀ ρ hpos.ne']
  have hF_cont : ContinuousOn F (Metric.closedBall y ρ) := by
    have hsub : Continuous (fun z : E ↦ z - chebyshevProj hs z) :=
      continuous_id.sub hs.continuous_chebyshevProj
    have hsc : ContinuousOn (fun z : E ↦ ρ / ‖z - chebyshevProj hs z‖) (Metric.closedBall y ρ) :=
      continuousOn_const.div hsub.norm.continuousOn fun z hz ↦
        (lt_of_lt_of_le hρ (hlower z hz)).ne'
    exact continuousOn_const.add (hsc.smul hsub.continuousOn)
  let g : C(Metric.closedBall y ρ, Metric.closedBall y ρ) :=
    ⟨fun z ↦ ⟨F z, hF_mem z z.property⟩,
      Continuous.subtype_mk (hF_cont.comp_continuous continuous_subtypeVal fun z ↦ z.property) _⟩
  obtain ⟨z, hz⟩ := TauCeti.brouwerFixedPoint_closedBall y hρ.le g
  have hFz : F z = (z : E) := congrArg Subtype.val hz
  set d : ℝ := ‖(z : E) - chebyshevProj hs z‖
  have hd_ge : ρ ≤ d := hlower z z.property
  have hd_pos : 0 < d := lt_of_lt_of_le hρ hd_ge
  have hzy_eq : (z : E) - y = (ρ / d) • ((z : E) - chebyshevProj hs z) := by
    have : y + (ρ / d) • ((z : E) - chebyshevProj hs z) = (z : E) := hFz
    exact (eq_sub_of_add_eq' this).symm
  have hnorm_zy : ‖(z : E) - y‖ = ρ := by
    rw [hzy_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hρ hd_pos)]
    exact div_mul_cancel₀ ρ hd_pos.ne'
  have hyp_eq : y - chebyshevProj hs z = (1 - ρ / d) • ((z : E) - chebyshevProj hs z) := by
    rw [sub_smul, one_smul, ← hzy_eq]
    abel
  have h1_sub : 0 ≤ 1 - ρ / d := sub_nonneg.mpr ((div_le_one hd_pos).mpr hd_ge)
  have hnorm_yp : ‖y - chebyshevProj hs z‖ = d - ρ := by
    rw [hyp_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg h1_sub, sub_mul, one_mul,
      div_mul_cancel₀ ρ hd_pos.ne']
  have hr_le : r ≤ d - ρ := by
    rw [← hnorm_yp, ← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem (chebyshevProj_mem hs z)
  have hd_eq : d = Metric.infDist (z : E) s := norm_sub_chebyshevProj_eq_infDist hs z
  exact ⟨z, hnorm_zy, by linarith⟩

private theorem exists_separating_unit_of_notMem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {s : Set E} (hs : IsChebyshev s)
    {x₀ : E} (hx₀ : x₀ ∉ s) :
    ∃ u : E, ‖u‖ = 1 ∧ ∀ p ∈ s, ⟪p - x₀, u⟫ ≤ -Metric.infDist x₀ s := by
  classical
  set r₀ : ℝ := Metric.infDist x₀ s
  have hr₀ : 0 < r₀ := by
    change 0 < Metric.infDist x₀ s
    rw [← norm_sub_chebyshevProj_eq_infDist hs x₀]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hx₀ (h ▸ chebyshevProj_mem hs x₀))
  let step : E → E := fun y ↦
    if hy : 0 < Metric.infDist y s then (exists_expanding_fixedPt hs hy).choose else y
  let y : ℕ → E := fun n ↦ Nat.rec x₀ (fun _ prev ↦ step prev) n
  have hrec : ∀ n : ℕ, 0 < Metric.infDist (y n) s ∧
      (3 / 2 : ℝ) ^ n * r₀ ≤ Metric.infDist (y n) s ∧
      r₀ ≤ Metric.infDist (y n) s - ‖y n - x₀‖ := by
    intro n
    induction n with
    | zero =>
      change 0 < Metric.infDist x₀ s ∧
        (3 / 2 : ℝ) ^ 0 * r₀ ≤ Metric.infDist x₀ s ∧
        r₀ ≤ Metric.infDist x₀ s - ‖x₀ - x₀‖
      simp only [pow_zero, one_mul, sub_self, norm_zero, sub_zero]
      exact ⟨hr₀, le_rfl, le_rfl⟩
    | succ n ih =>
      rcases ih with ⟨hpos, hpow, hdiff⟩
      have hyn1 : y (n + 1) = (exists_expanding_fixedPt hs hpos).choose := by
        change step (y n) = _
        simp [step, hpos]
      have hspec := (exists_expanding_fixedPt hs hpos).choose_spec
      rw [← hyn1] at hspec
      rcases hspec with ⟨hdist, hinf⟩
      have htri : ‖y (n + 1) - x₀‖ ≤ ‖y (n + 1) - y n‖ + ‖y n - x₀‖ :=
        norm_sub_le_norm_sub_add_norm_sub (y (n + 1)) (y n) x₀
      have hpos' : 0 < Metric.infDist (y (n + 1)) s := by linarith
      have hpow' : (3 / 2 : ℝ) ^ (n + 1) * r₀ ≤ Metric.infDist (y (n + 1)) s := by
        have : (3 / 2 : ℝ) ^ (n + 1) * r₀ = (3 / 2 : ℝ) * ((3 / 2 : ℝ) ^ n * r₀) := by ring
        linarith
      have hdiff' : r₀ ≤ Metric.infDist (y (n + 1)) s - ‖y (n + 1) - x₀‖ := by linarith
      exact ⟨hpos', hpow', hdiff'⟩
  have hnorm_ge : ∀ n : ℕ, Metric.infDist (y n) s - r₀ ≤ ‖y n - x₀‖ := by
    intro n
    have h1 : Metric.infDist (y n) s ≤ ‖y n - chebyshevProj hs x₀‖ := by
      rw [← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem (chebyshevProj_mem hs x₀)
    have h2 : ‖y n - chebyshevProj hs x₀‖ ≤ ‖y n - x₀‖ + ‖x₀ - chebyshevProj hs x₀‖ :=
      norm_sub_le_norm_sub_add_norm_sub (y n) x₀ (chebyshevProj hs x₀)
    have h3 : ‖x₀ - chebyshevProj hs x₀‖ = r₀ := norm_sub_chebyshevProj_eq_infDist hs x₀
    linarith
  have hd_pos : ∀ n : ℕ, 0 < ‖y (n + 1) - x₀‖ := by
    intro n
    have hpow := (hrec (n + 1)).2.1
    have hpow_gt : (1 : ℝ) < (3 / 2 : ℝ) ^ (n + 1) :=
      one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero n)
    have hgt : r₀ < (3 / 2 : ℝ) ^ (n + 1) * r₀ := lt_mul_of_one_lt_left hr₀ hpow_gt
    linarith [hnorm_ge (n + 1)]
  let u : ℕ → E := fun n ↦ ‖y (n + 1) - x₀‖⁻¹ • (y (n + 1) - x₀)
  have hu_mem : ∀ n : ℕ, u n ∈ Metric.sphere (0 : E) 1 := by
    intro n
    rw [Metric.mem_sphere, dist_zero_right]
    simp only [u, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hd_pos n))]
    exact inv_mul_cancel₀ (hd_pos n).ne'
  obtain ⟨v, hv_mem, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_sphere (0 : E) 1).tendsto_subseq hu_mem
  have hv_norm : ‖v‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hv_mem
  refine ⟨v, hv_norm, fun p hp ↦ ?_⟩
  have hd_tendsto : Tendsto (fun k ↦ ‖y (φ k + 1) - x₀‖) atTop atTop := by
    have hpow_top : Tendsto (fun k ↦ (3 / 2 : ℝ) ^ (φ k + 1) * r₀ - r₀) atTop atTop := by
      have h1 : Tendsto (fun n : ℕ ↦ (3 / 2 : ℝ) ^ n) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
      have h2 : Tendsto (fun k : ℕ ↦ φ k + 1) atTop atTop :=
        (tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop
      exact ((h1.comp h2).atTop_mul_const hr₀).atTop_add tendsto_const_nhds
    exact tendsto_atTop_mono (fun k ↦ by linarith [(hrec (φ k + 1)).2.1, hnorm_ge (φ k + 1)])
      hpow_top
  have hineq : ∀ k : ℕ, ⟪p - x₀, u (φ k)⟫ ≤ ‖p - x₀‖ ^ 2 / (2 * ‖y (φ k + 1) - x₀‖) - r₀ := by
    intro k
    set n := φ k + 1
    set d := ‖y n - x₀‖
    set r := Metric.infDist (y n) s
    have hd : 0 < d := hd_pos (φ k)
    have hr_le_norm : r ≤ ‖p - y n‖ := by
      rw [← dist_eq_norm, dist_comm]
      exact Metric.infDist_le_dist_of_mem hp
    have hr_nonneg : 0 ≤ r := (hrec n).1.le
    have hsq : r ^ 2 ≤ ‖p - y n‖ ^ 2 := by nlinarith
    have hexpand : ‖p - y n‖ ^ 2 =
        ‖p - x₀‖ ^ 2 - 2 * ⟪p - x₀, y n - x₀⟫ + d ^ 2 := by
      have hsub : p - y n = (p - x₀) - (y n - x₀) := by abel
      rw [hsub, norm_sub_sq_real]
    have hdiff : r₀ ≤ r - d := (hrec n).2.2
    have hsum : 2 * d ≤ r + d := by linarith
    have hprod : 2 * r₀ * d ≤ r ^ 2 - d ^ 2 := by
      have : r ^ 2 - d ^ 2 = (r - d) * (r + d) := by ring
      nlinarith
    have hinner : 2 * ⟪p - x₀, y n - x₀⟫ ≤ ‖p - x₀‖ ^ 2 - 2 * r₀ * d := by linarith
    have hu_inner : ⟪p - x₀, u (φ k)⟫ = d⁻¹ * ⟪p - x₀, y n - x₀⟫ := by
      simp only [u, n, d, real_inner_smul_right]
    rw [hu_inner]
    have h2d : 0 < 2 * d := by positivity
    rw [le_sub_iff_add_le, le_div_iff₀ h2d]
    have hmul : (d⁻¹ * ⟪p - x₀, y n - x₀⟫ + r₀) * (2 * d) =
        2 * ⟪p - x₀, y n - x₀⟫ + 2 * r₀ * d := by
      field_simp [hd.ne']
    linarith
  have hlim_lhs : Tendsto (fun k ↦ ⟪p - x₀, u (φ k)⟫) atTop (𝓝 ⟪p - x₀, v⟫) :=
    (continuous_const.inner continuous_id).continuousAt.tendsto.comp hφ_lim
  have hlim_rhs : Tendsto (fun k ↦ ‖p - x₀‖ ^ 2 / (2 * ‖y (φ k + 1) - x₀‖) - r₀)
      atTop (𝓝 (-r₀)) := by
    have hdenom : Tendsto (fun k ↦ 2 * ‖y (φ k + 1) - x₀‖) atTop atTop :=
      hd_tendsto.const_mul_atTop (by norm_num)
    have hdiv : Tendsto (fun k ↦ ‖p - x₀‖ ^ 2 / (2 * ‖y (φ k + 1) - x₀‖)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hdenom
    simpa using hdiv.sub_const r₀
  exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall hineq)

/-- **Motzkin's theorem**: every Chebyshev subset of a finite-dimensional real inner product space
is convex. -/
theorem IsChebyshev.convex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} (hs : IsChebyshev s) : Convex ℝ s := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  by_contra hnot
  set x₀ : E := a • p₁ + b • p₂
  obtain ⟨u, _, hu⟩ := exists_separating_unit_of_notMem hs hnot
  have hr₀ : 0 < Metric.infDist x₀ s := by
    rw [← norm_sub_chebyshevProj_eq_infDist hs x₀]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hnot (h ▸ chebyshevProj_mem hs x₀))
  have h1 : ⟪p₁ - x₀, u⟫ < 0 := lt_of_le_of_lt (hu p₁ hp₁) (neg_lt_zero.mpr hr₀)
  have h2 : ⟪p₂ - x₀, u⟫ < 0 := lt_of_le_of_lt (hu p₂ hp₂) (neg_lt_zero.mpr hr₀)
  have hzero : a • (p₁ - x₀) + b • (p₂ - x₀) = 0 := by
    simp only [x₀, smul_sub]
    have hcomb : a • (a • p₁ + b • p₂) + b • (a • p₁ + b • p₂) = a • p₁ + b • p₂ := by
      rw [← add_smul, hab, one_smul]
    calc
      a • p₁ - a • (a • p₁ + b • p₂) + (b • p₂ - b • (a • p₁ + b • p₂))
          = (a • p₁ + b • p₂) - (a • (a • p₁ + b • p₂) + b • (a • p₁ + b • p₂)) := by abel
      _ = 0 := by rw [hcomb, sub_self]
  have hinner_zero : a * ⟪p₁ - x₀, u⟫ + b * ⟪p₂ - x₀, u⟫ = 0 := by
    calc
      a * ⟪p₁ - x₀, u⟫ + b * ⟪p₂ - x₀, u⟫
          = ⟪a • (p₁ - x₀) + b • (p₂ - x₀), u⟫ := by
              rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      _ = 0 := by rw [hzero, inner_zero_left]
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    rw [hb1, zero_mul, zero_add, one_mul] at hinner_zero
    linarith
  · nlinarith

end Motzkin

section MetricProjAndZarantonello

/-- In a finite-dimensional real inner product space, the Chebyshev projection onto a Chebyshev
set coincides pointwise with `Optimization.metricProj`. -/
theorem chebyshevProj_eq_metricProj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} (hs : IsChebyshev s) (x : E) :
    chebyshevProj hs x = Optimization.metricProj s x := by
  have hne : s.Nonempty := hs.isProximinal.nonempty
  have hcl : IsClosed s := hs.isClosed
  have hconv : Convex ℝ s := hs.convex
  rw [Optimization.eq_metricProj_iff hne hcl hconv]
  have hmem : chebyshevProj hs x ∈ Metric.metricProjSet s x := by
    rw [← metricProjSet_eq_metric]
    exact chebyshevProj_mem_metricProjSet hs x
  exact (Metric.mem_metricProjSet_iff_inner_le_zero hconv).mp hmem

/-- **Zarantonello's directional derivative formula**: for a Chebyshev subset `s` of a
finite-dimensional real inner product space and `c ∈ s`, the right-hand directional derivative of
`t ↦ chebyshevProj hs (c + t • h)` at `0` is the metric projection of `h` onto the Bouligand
tangent cone of `s` at `c`. -/
theorem hasDerivWithinAt_chebyshevProj_tangentCone {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {s : Set E} (hs : IsChebyshev s)
    {c : E} (hc : c ∈ s) (h : E) :
    HasDerivWithinAt (fun t : ℝ ↦ chebyshevProj hs (c + t • h))
      (Optimization.metricProj (Optimization.bouligandTangentCone s c) h) (Set.Ici 0) 0 := by
  have hne : s.Nonempty := ⟨c, hc⟩
  have hcl : IsClosed s := hs.isClosed
  have hconv : Convex ℝ s := hs.convex
  set T : Set E := Optimization.bouligandTangentCone s c
  set w₀ : E := Optimization.metricProj T h
  have hT_ne : T.Nonempty := ⟨0, Optimization.zero_mem_bouligandTangentCone hc⟩
  have hT_cl : IsClosed T := Optimization.isClosed_bouligandTangentCone s c
  have hT_conv : Convex ℝ T := Optimization.convex_bouligandTangentCone hconv hc
  have hT_eq : T = closure (Optimization.radialCone s c) :=
    Optimization.bouligandTangentCone_eq_closure_radialCone hconv hc
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hIci_sdiff : Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 := by
    ext t
    simp [lt_iff_le_and_ne, ne_comm]
  rw [hIci_sdiff]
  let z : ℝ → E := fun t ↦ t⁻¹ • (chebyshevProj hs (c + t • h) - c)
  have hslope_eq : slope (fun t : ℝ ↦ chebyshevProj hs (c + t • h)) 0 = z := by
    funext t
    simp [slope, z, vsub_eq_sub, chebyshevProj_eq_self_of_mem hs hc]
  rw [hslope_eq]
  have hz_mem_T : ∀ t ∈ Set.Ioi (0 : ℝ), z t ∈ T := by
    intro t ht
    have hrad : z t ∈ Optimization.radialCone s c := by
      rw [Optimization.mem_radialCone_iff]
      exact ⟨hc, t⁻¹, inv_nonneg.mpr ht.le, chebyshevProj hs (c + t • h),
        chebyshevProj_mem hs _, rfl⟩
    exact Optimization.radialCone_subset_bouligandTangentCone hconv hc hrad
  have hz_ball : ∀ᶠ t in 𝓝[>] (0 : ℝ), z t ∈ Metric.closedBall (0 : E) ‖h‖ := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Metric.mem_closedBall, dist_zero_right]
    have hlip : ‖chebyshevProj hs (c + t • h) - chebyshevProj hs c‖ ≤ ‖(c + t • h) - c‖ := by
      rw [chebyshevProj_eq_metricProj hs, chebyshevProj_eq_metricProj hs]
      have := (Optimization.lipschitzWith_one_metricProj s).norm_sub_le (c + t • h) c
      simpa using this
    rw [chebyshevProj_eq_self_of_mem hs hc, add_sub_cancel_left] at hlip
    simp only [z, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
    calc
      t⁻¹ * ‖chebyshevProj hs (c + t • h) - c‖ ≤ t⁻¹ * ‖t • h‖ :=
        mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr ht.le)
      _ = t⁻¹ * (t * ‖h‖) := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      _ = ‖h‖ := inv_mul_cancel_left₀ ht.ne' ‖h‖
  refine (isCompact_closedBall (0 : E) ‖h‖).tendsto_nhds_of_unique_mapClusterPt hz_ball ?_
  intro w _ hw
  have hw_mem_T : w ∈ T := by
    have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), z t ∈ T := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact hz_mem_T t ht
    exact hT_cl.mem_of_mapClusterPt hw hmem
  have hw_rad : ∀ v ∈ Optimization.radialCone s c, ⟪h - w, v - w⟫ ≤ 0 := by
    intro v hv
    rw [Optimization.mem_radialCone_iff] at hv
    rcases hv with ⟨_, a, ha, y, hy, rfl⟩
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ⟪h - z t, a • (y - c) - z t⟫ ≤ 0 := by
      have hta : ∀ᶠ t in 𝓝[>] (0 : ℝ), t * a ≤ 1 := by
        have ht0 : Tendsto (fun t : ℝ ↦ t * a) (𝓝[>] 0) (𝓝 (0 * a)) :=
          (continuous_id.mul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        rw [zero_mul] at ht0
        exact ht0.eventually (Iic_mem_nhds zero_lt_one)
      filter_upwards [self_mem_nhdsWithin, hta] with t ht hta_le
      have hmem_s : c + t • (a • (y - c)) ∈ s := by
        have hEq : c + t • (a • (y - c)) = (1 - t * a) • c + (t * a) • y := by
          rw [smul_smul, smul_sub, sub_smul, one_smul]
          abel
        rw [hEq]
        exact hconv hc hy (sub_nonneg.mpr hta_le) (mul_nonneg ht.le ha) (by ring)
      have hvi : ⟪(c + t • h) - chebyshevProj hs (c + t • h),
          (c + t • (a • (y - c))) - chebyshevProj hs (c + t • h)⟫ ≤ 0 := by
        rw [chebyshevProj_eq_metricProj hs]
        exact Optimization.inner_sub_metricProj_le_zero hne hcl hconv (c + t • h) hmem_s
      have htz : t • z t = chebyshevProj hs (c + t • h) - c := by
        simp only [z, smul_inv_smul₀ ht.ne']
      have harg1 : (c + t • h) - chebyshevProj hs (c + t • h) = t • (h - z t) := by
        rw [smul_sub, htz]; abel
      have harg2 : (c + t • (a • (y - c))) - chebyshevProj hs (c + t • h) =
          t • (a • (y - c) - z t) := by
        rw [smul_sub t (a • (y - c)) (z t), htz]; abel
      rw [harg1, harg2, real_inner_smul_left, real_inner_smul_right] at hvi
      have ht2 : 0 < t * t := mul_pos ht ht
      nlinarith
    have hcl_set : IsClosed {q : E | ⟪h - q, a • (y - c) - q⟫ ≤ 0} :=
      isClosed_le ((continuous_const.sub continuous_id).inner
        (continuous_const.sub continuous_id)) continuous_const
    exact hcl_set.mem_of_mapClusterPt hw hev
  have hw_T : ∀ v ∈ T, ⟪h - w, v - w⟫ ≤ 0 := by
    intro v hv
    rw [hT_eq] at hv
    have hcl_v : IsClosed {q : E | ⟪h - w, q - w⟫ ≤ 0} :=
      isClosed_le (continuous_const.inner (continuous_id.sub continuous_const)) continuous_const
    exact (closure_minimal (fun q hq ↦ hw_rad q hq) hcl_v) hv
  exact (Optimization.eq_metricProj_iff hT_ne hT_cl hT_conv).mpr ⟨hw_mem_T, hw_T⟩

end MetricProjAndZarantonello

section AffineCharacterization

/-- The Chebyshev projection onto a nonempty affine subspace of a finite-dimensional real inner
product space is smooth (`C^∞`). -/
theorem contDiff_chebyshevProj_of_affineSubspace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (A : AffineSubspace ℝ E) [Nonempty A]
    (hA : IsChebyshev (A : Set E)) : ContDiff ℝ (⊤ : ℕ∞) (chebyshevProj hA) := by
  obtain ⟨p₀, hp₀⟩ := ‹Nonempty A›
  set V : Submodule ℝ E := A.direction
  have hproj_eq : chebyshevProj hA = fun x : E ↦ p₀ + V.starProjection (x - p₀) := by
    funext x
    symm
    rw [eq_chebyshevProj_iff_forall_norm_sub_le hA]
    set u : E := V.starProjection (x - p₀)
    have hu_mem : u ∈ V := V.starProjection_apply_mem (x - p₀)
    have hgx_mem : p₀ + u ∈ (A : Set E) := by
      have : u +ᵥ p₀ ∈ A := AffineSubspace.vadd_mem_of_mem_direction hu_mem hp₀
      simpa [vadd_eq_add, add_comm] using this
    refine ⟨hgx_mem, fun y hy ↦ ?_⟩
    have hyv : y - p₀ ∈ V := by
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hy hp₀
    have horth : x - (p₀ + u) ∈ Vᗮ := by
      have h1 : (x - p₀) - u ∈ Vᗮ := V.sub_starProjection_mem_orthogonal (x - p₀)
      simpa [sub_sub] using h1
    have hdiff_v : y - (p₀ + u) ∈ V := by
      have : y - (p₀ + u) = (y - p₀) - u := by abel
      rw [this]
      exact V.sub_mem hyv hu_mem
    have hinner : ⟪x - (p₀ + u), (p₀ + u) - y⟫ = 0 := by
      have h0 : ⟪x - (p₀ + u), y - (p₀ + u)⟫ = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal V _).mp horth _ hdiff_v
      rw [← neg_sub (y : E) (p₀ + u), inner_neg_right, h0, neg_zero]
    have hsq : ‖x - (p₀ + u)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      have hadd : x - y = (x - (p₀ + u)) + ((p₀ + u) - y) := by abel
      rw [hadd, norm_add_sq_real, hinner, mul_zero, add_zero]
      linarith [sq_nonneg ‖(p₀ + u) - y‖]
    nlinarith [norm_nonneg (x - (p₀ + u)), norm_nonneg (x - y)]
  rw [hproj_eq]
  exact contDiff_const.add
    (V.starProjection.contDiff.comp (contDiff_id.sub contDiff_const))

private theorem mem_intrinsicInterior_of_tangentCone_eq_direction {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {s : Set E} (hconv : Convex ℝ s) {c : E} (hc : c ∈ s)
    (hT : Optimization.bouligandTangentCone s c = ((affineSpan ℝ s).direction : Set E)) :
    c ∈ intrinsicInterior ℝ s := by
  set A : AffineSubspace ℝ E := affineSpan ℝ s
  set V : Submodule ℝ E := A.direction
  have hcA : c ∈ A := subset_affineSpan ℝ s hc
  have hto_mem : ∀ v : V, c + (v : E) ∈ A := fun v ↦ by
    have : (v : E) +ᵥ c ∈ A := AffineSubspace.vadd_mem_of_mem_direction v.property hcA
    simpa [vadd_eq_add, add_comm] using this
  have hinv_mem : ∀ a : A, (a : E) - c ∈ V := fun a ↦ by
    simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction a.property hcA
  let e : V ≃ₜ A :=
    { toFun := fun v ↦ ⟨c + (v : E), hto_mem v⟩
      invFun := fun a ↦ ⟨(a : E) - c, hinv_mem a⟩
      left_inv := fun v ↦ Subtype.ext (add_sub_cancel_left c (v : E))
      right_inv := fun a ↦ Subtype.ext (add_sub_cancel c (a : E))
      continuous_toFun :=
        Continuous.subtype_mk (continuous_const.add continuous_subtypeVal) hto_mem
      continuous_invFun :=
        Continuous.subtype_mk (continuous_subtypeVal.sub continuous_const) hinv_mem }
  let U : Set V := {v : V | c + (v : E) ∈ s}
  have hU_eq : U = e ⁻¹' ((↑) ⁻¹' s : Set A) := by
    ext v; rfl
  have hU_conv : Convex ℝ U := by
    intro v₁ hv₁ v₂ hv₂ a b ha hb hab
    change c + ((a • v₁ + b • v₂ : V) : E) ∈ s
    have hEq : c + ((a • v₁ + b • v₂ : V) : E) = a • (c + (v₁ : E)) + b • (c + (v₂ : E)) := by
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, smul_add]
      have hc1 : a • c + b • c = c := by rw [← add_smul, hab, one_smul]
      calc
        c + (a • (v₁ : E) + b • (v₂ : E))
            = (a • c + b • c) + (a • (v₁ : E) + b • (v₂ : E)) := by rw [hc1]
        _ = (a • c + a • (v₁ : E)) + (b • c + b • (v₂ : E)) := by abel
    rw [hEq]
    exact hconv hv₁ hv₂ ha hb hab
  obtain ⟨x₁, hx₁⟩ := Set.Nonempty.intrinsicInterior hconv ⟨c, hc⟩
  rw [mem_intrinsicInterior] at hx₁
  rcases hx₁ with ⟨a₁, ha₁_int, rfl⟩
  have hv₁_int : e.symm a₁ ∈ interior U := by
    rw [hU_eq, ← e.preimage_interior]
    simpa using ha₁_int
  have h0_int : (0 : V) ∈ interior U := by
    by_contra h0_not
    obtain ⟨φ, hφ⟩ := geometric_hahn_banach_point_open hU_conv.interior isOpen_interior h0_not
    have hφ_pos : ∀ v ∈ interior U, 0 < φ v := by
      intro v hv
      simpa using hφ v hv
    have hφ_nonneg_U : ∀ v ∈ U, 0 ≤ φ v := by
      intro v hv
      have hseg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < (1 - t) * φ v + t * φ (e.symm a₁) := by
        intro t ht
        have hmem : v + t • (e.symm a₁ - v) ∈ interior U :=
          hU_conv.add_smul_sub_mem_interior hv hv₁_int ⟨ht.1, ht.2.le⟩
        have hval : 0 < φ (v + t • (e.symm a₁ - v)) := hφ_pos _ hmem
        have hlin : φ (v + t • (e.symm a₁ - v)) = (1 - t) * φ v + t * φ (e.symm a₁) := by
          simp only [map_add, map_smul, map_sub, smul_eq_mul]
          ring
        linarith
      by_contra hlt
      push Not at hlt
      have hpos1 : 0 < φ (e.symm a₁) := hφ_pos _ hv₁_int
      have hnegv : 0 < -φ v := neg_pos.mpr hlt
      set t₀ : ℝ := (-φ v) / (2 * (φ (e.symm a₁) - φ v))
      have hdenom : 0 < φ (e.symm a₁) - φ v := by linarith
      have ht₀_pos : 0 < t₀ := div_pos hnegv (by positivity)
      have ht₀_lt : t₀ < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      have hgt := hseg t₀ ⟨ht₀_pos, ht₀_lt⟩
      have hcalc : (1 - t₀) * φ v + t₀ * φ (e.symm a₁) = φ v / 2 := by
        have hne_d : φ (e.symm a₁) - φ v ≠ 0 := hdenom.ne'
        simp only [t₀]
        field_simp [hne_d]
        ring
      linarith
    have hrad_nonneg : ∀ v : V, (v : E) ∈ Optimization.radialCone s c → 0 ≤ φ v := by
      intro v hv
      rw [Optimization.mem_radialCone_iff] at hv
      rcases hv with ⟨_, t, ht, y, hy, hvy⟩
      let u : V := ⟨y - c, by
        simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ s hy) hcA⟩
      have hu_mem : u ∈ U := by
        change c + (y - c) ∈ s
        simpa using hy
      have hv_eq : v = t • u := Subtype.ext (by simpa [u] using hvy)
      rw [hv_eq, map_smul, smul_eq_mul]
      exact mul_nonneg ht (hφ_nonneg_U u hu_mem)
    have hφ_nonneg_all : ∀ v : V, 0 ≤ φ v := by
      intro v
      have hv_cl : (v : E) ∈ closure (Optimization.radialCone s c) := by
        rw [← Optimization.bouligandTangentCone_eq_closure_radialCone hconv hc, hT]
        exact v.property
      rw [Metric.mem_closure_iff] at hv_cl
      have hseq : ∀ n : ℕ, ∃ w : V, (w : E) ∈ Optimization.radialCone s c ∧
          dist w v < (1 : ℝ) / (n + 1) := by
        intro n
        obtain ⟨x, hx_rad, hdist⟩ := hv_cl ((1 : ℝ) / (n + 1)) (by positivity)
        have hxV : x ∈ V := by
          have : x ∈ Optimization.bouligandTangentCone s c :=
            Optimization.radialCone_subset_bouligandTangentCone hconv hc hx_rad
          rwa [hT] at this
        exact ⟨⟨x, hxV⟩, hx_rad, by rwa [dist_comm]⟩
      choose w hw_rad hw_dist using hseq
      have hw_lim : Tendsto w atTop (𝓝 v) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        refine ⟨N, fun n hn ↦ lt_trans (hw_dist n) (lt_of_le_of_lt ?_ hN)⟩
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
      have hφ_lim : Tendsto (fun n ↦ φ (w n)) atTop (𝓝 (φ v)) :=
        φ.continuous.continuousAt.tendsto.comp hw_lim
      exact ge_of_tendsto hφ_lim (Eventually.of_forall fun n ↦ hrad_nonneg (w n) (hw_rad n))
    have hpos1 : 0 < φ (e.symm a₁) := hφ_pos _ hv₁_int
    have hneg1 : 0 ≤ φ (-e.symm a₁) := hφ_nonneg_all (-e.symm a₁)
    rw [map_neg] at hneg1
    linarith
  rw [mem_intrinsicInterior]
  refine ⟨e 0, ?_, by simp [e]⟩
  rw [hU_eq, ← e.preimage_interior] at h0_int
  exact h0_int

/-- **Differentiability characterization of Chebyshev projections**: the Chebyshev projection onto
a Chebyshev subset of a finite-dimensional real inner product space is globally differentiable if
and only if the subset is an affine subspace. -/
theorem differentiable_chebyshevProj_iff_isAffine {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {s : Set E} (hs : IsChebyshev s) :
    Differentiable ℝ (chebyshevProj hs) ↔ ∃ A : AffineSubspace ℝ E, (A : Set E) = s := by
  constructor
  · intro hdiff
    have hne : s.Nonempty := hs.isProximinal.nonempty
    have hcl : IsClosed s := hs.isClosed
    have hconv : Convex ℝ s := hs.convex
    set A : AffineSubspace ℝ E := affineSpan ℝ s
    refine ⟨A, ?_⟩
    have hsub : s ⊆ (A : Set E) := subset_affineSpan ℝ s
    have hopen : IsOpen ((↑) ⁻¹' s : Set A) := by
      rw [← interior_eq_iff_isOpen]
      refine Set.Subset.antisymm interior_subset fun a ha ↦ ?_
      have ha_s : (a : E) ∈ s := ha
      set T : Set E := Optimization.bouligandTangentCone s a
      set L : E →L[ℝ] E := fderiv ℝ (chebyshevProj hs) a
      have hL_eq : ∀ h : E, L h = Optimization.metricProj T h := by
        intro h
        have hline : HasDerivAt (fun t : ℝ ↦ (a : E) + t • h) h 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add (a : E)
        have hcomp : HasDerivAt (fun t : ℝ ↦ chebyshevProj hs ((a : E) + t • h)) (L h) 0 := by
          have hf : HasFDerivAt (chebyshevProj hs) L ((a : E) + (0 : ℝ) • h) := by
            simpa [L] using (hdiff a).hasFDerivAt
          simpa [Function.comp_def] using hf.comp_hasDerivAt 0 hline
        have hwithin1 : HasDerivWithinAt (fun t : ℝ ↦ chebyshevProj hs ((a : E) + t • h))
            (L h) (Set.Ici 0) 0 := hcomp.hasDerivWithinAt
        have hwithin2 := hasDerivWithinAt_chebyshevProj_tangentCone hs ha_s h
        exact (hwithin1.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
          (hwithin2.derivWithin (uniqueDiffWithinAt_Ici 0))
      have hT_eq_range : T = Set.range L := by
        ext v
        constructor
        · intro hv
          refine ⟨v, ?_⟩
          rw [hL_eq v, Optimization.metricProj_eq_self hv]
        · rintro ⟨h, rfl⟩
          rw [hL_eq h]
          exact Optimization.metricProj_mem ⟨0, Optimization.zero_mem_bouligandTangentCone ha_s⟩
            (Optimization.isClosed_bouligandTangentCone s a)
            (Optimization.convex_bouligandTangentCone hconv ha_s) h
      have hT_eq_dir : T = (A.direction : Set E) := by
        apply Set.Subset.antisymm
        · change Optimization.bouligandTangentCone s a ⊆ (A.direction : Set E)
          rw [Optimization.bouligandTangentCone_eq_closure_radialCone hconv ha_s]
          have hrad_sub : Optimization.radialCone s a ⊆ (A.direction : Set E) := by
            intro v hv
            rw [Optimization.mem_radialCone_iff] at hv
            rcases hv with ⟨_, t, _, y, hy, rfl⟩
            have hy_sub : y - (a : E) ∈ A.direction := by
              simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction (hsub hy) a.property
            exact A.direction.smul_mem t hy_sub
          exact closure_minimal hrad_sub (Submodule.isClosed_of_finiteDimensional A.direction)
        · have hspan_eq : A.direction = Submodule.span ℝ (s -ᵥ s) := by
            rw [direction_affineSpan, vectorSpan_def]
          have hsub_range : (s -ᵥ s : Set E) ⊆ (LinearMap.range L.toLinearMap : Set E) := by
            intro v hv
            rcases Set.mem_vsub.mp hv with ⟨x, hx, y, hy, rfl⟩
            have hx_T : x - (a : E) ∈ T :=
              Optimization.radialCone_subset_bouligandTangentCone hconv ha_s
                (Optimization.sub_mem_radialCone ha_s hx)
            have hy_T : y - (a : E) ∈ T :=
              Optimization.radialCone_subset_bouligandTangentCone hconv ha_s
                (Optimization.sub_mem_radialCone ha_s hy)
            rw [hT_eq_range] at hx_T hy_T
            have hdiff_mem : (x - (a : E)) - (y - (a : E)) ∈ LinearMap.range L.toLinearMap :=
              (LinearMap.range L.toLinearMap).sub_mem hx_T hy_T
            simpa [vsub_eq_sub, sub_sub_sub_cancel_right] using hdiff_mem
          have hle : A.direction ≤ LinearMap.range L.toLinearMap := by
            rw [hspan_eq]
            exact Submodule.span_le.mpr hsub_range
          intro v hv
          rw [hT_eq_range]
          exact hle hv
      have ha_int := mem_intrinsicInterior_of_tangentCone_eq_direction hconv ha_s hT_eq_dir
      rw [mem_intrinsicInterior] at ha_int
      rcases ha_int with ⟨b, hb, hba⟩
      have hba_eq : b = a := Subtype.ext hba
      rwa [← hba_eq]
    have hclosed : IsClosed ((↑) ⁻¹' s : Set A) := hcl.preimage continuous_subtypeVal
    have hnonempty : ((↑) ⁻¹' s : Set A).Nonempty := by
      obtain ⟨c, hc⟩ := hne
      exact ⟨⟨c, hsub hc⟩, hc⟩
    have hconn : ConnectedSpace A :=
      Subtype.connectedSpace ⟨by
        obtain ⟨c, hc⟩ := hne
        exact ⟨c, hsub hc⟩, A.convex.isPreconnected⟩
    have huniv : ((↑) ⁻¹' s : Set A) = Set.univ :=
      IsClopen.eq_univ ⟨hclosed, hopen⟩ hnonempty
    ext x
    constructor
    · intro hx
      have : (⟨x, hx⟩ : A) ∈ ((↑) ⁻¹' s : Set A) := by
        rw [huniv]; trivial
      exact this
    · exact fun hx ↦ hsub hx
  · rintro ⟨A, rfl⟩
    have : Nonempty A := by
      obtain ⟨c, hc⟩ := hs.isProximinal.nonempty
      exact ⟨⟨c, hc⟩⟩
    exact (contDiff_chebyshevProj_of_affineSubspace A hs).differentiable (by simp)

private theorem isChebyshev_of_nonempty_isClosed_convex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {s : Set E} (hne : s.Nonempty)
    (hcl : IsClosed s) (hconv : Convex ℝ s) : IsChebyshev s := by
  have hunp : Metric.unpSet s = Set.univ :=
    Metric.unpSet_eq_univ_of_isClosed_convex hne hcl hconv
  rw [isChebyshev_def]
  intro x
  have hx : x ∈ Metric.unpSet s := by rw [hunp]; trivial
  rw [Metric.mem_unpSet_iff, Metric.hasUniqueNearestPoint_iff] at hx
  simpa [metricProjSet_eq_metric] using hx

/-- **Differentiability characterization of `Optimization.metricProj`**: for a nonempty closed
convex subset `s` of a finite-dimensional real inner product space, `Optimization.metricProj s`
is globally differentiable if and only if `s` is an affine subspace. -/
theorem differentiable_metricProj_iff_isAffine {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {s : Set E} (hne : s.Nonempty)
    (hcl : IsClosed s) (hconv : Convex ℝ s) :
    Differentiable ℝ (Optimization.metricProj s) ↔ ∃ A : AffineSubspace ℝ E, (A : Set E) = s := by
  have hs : IsChebyshev s := isChebyshev_of_nonempty_isClosed_convex hne hcl hconv
  have heq : chebyshevProj hs = Optimization.metricProj s :=
    funext (chebyshevProj_eq_metricProj hs)
  rw [← heq]
  exact differentiable_chebyshevProj_iff_isAffine hs

end AffineCharacterization

section Witnesses

/-- Positive witness: the Chebyshev projection onto the first coordinate line in
`EuclideanSpace ℝ (Fin 2)` is globally differentiable. -/
theorem differentiable_chebyshevProj_euclideanFstAxisSubmodule :
    Differentiable ℝ (chebyshevProj isChebyshev_euclideanFstAxisSubmodule) := by
  rw [differentiable_chebyshevProj_iff_isAffine]
  exact ⟨euclideanFstAxisSubmodule.toAffineSubspace, rfl⟩

/-- The closed unit interval `[0, 1] ⊆ ℝ` is a Chebyshev set. -/
theorem isChebyshev_Icc_zero_one : IsChebyshev (Set.Icc (0 : ℝ) 1) :=
  isChebyshev_of_nonempty_isClosed_convex ⟨0, by norm_num⟩ isClosed_Icc (convex_Icc (0 : ℝ) 1)

/-- Negative witness: the Chebyshev projection onto `[0, 1] ⊆ ℝ` is not globally differentiable. -/
theorem not_differentiable_chebyshevProj_Icc_zero_one :
    ¬ Differentiable ℝ (chebyshevProj isChebyshev_Icc_zero_one) := by
  rw [differentiable_chebyshevProj_iff_isAffine]
  rintro ⟨A, hA⟩
  have h0 : (0 : ℝ) ∈ A := by rw [← SetLike.mem_coe, hA]; norm_num
  have h1 : (1 : ℝ) ∈ A := by rw [← SetLike.mem_coe, hA]; norm_num
  have hdir : (1 : ℝ) ∈ A.direction := by
    simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction h1 h0
  have h2 : (2 : ℝ) ∈ A := by
    have := AffineSubspace.vadd_mem_of_mem_direction (A.direction.smul_mem (2 : ℝ) hdir) h0
    simpa [vadd_eq_add] using this
  have h2_mem : (2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by rwa [← hA]
  norm_num at h2_mem

end Witnesses

end NormedSpace
