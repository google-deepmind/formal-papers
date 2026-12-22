/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Hyperbolic.KleinBall
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Curvature.Basic
public import TauCeti.MeasureTheory.Covering.PackingNumber

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Volumetric Covering Bounds, Space-Form Volume Factors, and Hyperbolic Plane Area

Volumetric covering inequalities on metric measure spaces, finite-dimensional real normed spaces
with additive Haar measure, constant-curvature space-form volume comparison models, and the
Lorentz-invariant Riemannian area measure on the hyperbolic plane
`PaperLib.Geometry.Hyperbolic.HyperboloidSpace (EuclideanSpace ℝ (Fin 2))`.

Starting from `TauCeti.coveringNumber_mul_le_measure_cthickening`, we establish the dual covering
lower bound from ball-measure upper bounds, curved-space volumetric covering ratio transfers,
Euclidean volumetric covering bounds (including the convex `3 ^ d` ratio bound), the space-form
ball volume factor `∫ t in (0 : ℝ)..r, (TauCeti.curvatureSine κ t) ^ (n - 1)` yielding curved-space
covering-number ratios and local polynomial ball covering under nonpositive curvature (`1 ≤ n`),
and the Borel measure `MeasureTheory.hyperbolicAreaMeasure` on
`PaperLib.Geometry.Hyperbolic.HyperboloidSpace (EuclideanSpace ℝ (Fin 2))` whose closed geodesic
  balls of radius `ρ ≥ 0`
at every center have exact area `2 * π * (cosh ρ - 1) = 2 * π * spaceFormBallVolFactor (-1) 2 ρ`.

## Main declarations

- `MeasureTheory.measure_le_coveringNumber_mul_of_measure_closedBall_le`,
  `MeasureTheory.coveringNumber_mul_le_of_ball_measure_bounds`,
  `MeasureTheory.coveringNumber_le_of_ball_measure_bounds`
- `MeasureTheory.addHaar_closedBall_scaling`, `MeasureTheory.normedSpace_volumetric_covering_lower`,
  `MeasureTheory.normedSpace_volumetric_covering_minkowski`,
  `MeasureTheory.cthickening_subset_three_halves_smul_closure_of_convex`,
  `MeasureTheory.cthickening_subset_three_halves_smul_of_convex`,
  `MeasureTheory.normedSpace_convex_covering_three_div`,
  `MeasureTheory.normedSpace_convex_covering_ratio_three_pow`
- `MeasureTheory.sinhDivId`, `MeasureTheory.spaceFormBallVolFactor`,
  `MeasureTheory.spaceFormBallVolFactor_pos`, `MeasureTheory.spaceFormBallVolFactor_mono`,
  `MeasureTheory.spaceFormBallVolFactor_anti_curvature`,
  `MeasureTheory.spaceFormBallVolFactor_flat`, `MeasureTheory.spaceFormBallVolFactor_neg_two`,
  `MeasureTheory.spaceFormBallVolFactor_div_le_of_nonpos`
- `MeasureTheory.coveringNumber_ratio_of_spaceForm`,
  `MeasureTheory.coveringNumber_ratio_of_spaceForm_local`,
  `MeasureTheory.coveringNumber_inter_closedBall_le_poly`
- `PaperLib.Geometry.Hyperbolic.HyperboloidSpace.instMeasurableSpace`,
  `PaperLib.Geometry.Hyperbolic.HyperboloidSpace.instBorelSpace`,
  `MeasureTheory.hyperboloidSpatialHomeomorph`, `MeasureTheory.hyperboloidPlaneSpatialEquiv`,
  `MeasureTheory.hyperbolicAreaMeasure`, `MeasureTheory.hyperbolicAreaMeasure_closedBall_origin`,
  `MeasureTheory.hyperbolicAreaMeasure_closedBall`,
  `MeasureTheory.hyperbolicAreaMeasure_closedBall_le_and_ge`
- `MeasureTheory.euclidean_plane_convex_covering_witness`,
  `MeasureTheory.hyperbolic_plane_volumetric_growth_witness`,
  `MeasureTheory.hyperbolicAreaMeasure_local_poly_covering_witness`

## References

* Shih-Yu Chang, *Geometric Approach For Majorizing Measures on Hadamard Manifolds*,
  arXiv:2208.03400 (2022) (CC BY 4.0). -/

public section
open PaperLib.Geometry.Hyperbolic

open Metric Set Module Filter
open scoped ENNReal NNReal Topology InnerProductSpace

namespace MeasureTheory

/-! ### General Metric-Measure Volumetric Covering and Ratio Transfer -/

section MetricMeasureVolumetric

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  {μ : Measure X} {A B : Set X} {ε : ℝ≥0}

/-- **Volumetric lower bound on the covering number.** If every closed `ε`-ball centered in `A`
has `μ`-measure at most `M` (with `M ≠ 0` or finite covering number), then
`μ A ≤ coveringNumber ε A * M`. -/
theorem measure_le_coveringNumber_mul_of_measure_closedBall_le {M : ℝ≥0∞}
    (hM : ∀ x ∈ A, μ (Metric.closedBall x ε) ≤ M)
    (hM₀ : M ≠ 0 ∨ Metric.coveringNumber ε A ≠ ⊤) :
    μ A ≤ (Metric.coveringNumber ε A : ℝ≥0∞) * M := by
  rcases eq_or_ne (Metric.coveringNumber ε A) ⊤ with htop | hfin
  · rw [htop, ENat.toENNReal_top, ENNReal.top_mul (hM₀.resolve_right (not_not.mpr htop))]
    exact le_top
  · obtain ⟨C, hCA, hCfin, hCcov, hCcard⟩ := Metric.exists_set_encard_eq_coveringNumber hfin
    have hsub : A ⊆ ⋃ x ∈ C, Metric.closedBall x ε := fun y hy ↦ by
      obtain ⟨x, hxC, hxy⟩ := hCcov hy
      refine mem_biUnion hxC ?_
      rwa [Metric.mem_closedBall, ← ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg ε),
        ← edist_dist, ENNReal.ofReal_coe_nnreal]
    calc μ A ≤ μ (⋃ x ∈ C, Metric.closedBall x ε) := measure_mono hsub
      _ ≤ ∑ x ∈ hCfin.toFinset, μ (Metric.closedBall x ε) := by
          simpa only [Finite.mem_toFinset] using
            measure_biUnion_finset_le hCfin.toFinset (fun x ↦ Metric.closedBall x ε)
      _ ≤ ∑ _x ∈ hCfin.toFinset, M :=
          Finset.sum_le_sum fun x hx ↦ hM x (hCA (hCfin.mem_toFinset.1 hx))
      _ = (Metric.coveringNumber ε A : ℝ≥0∞) * M := by
          rw [Finset.sum_const, nsmul_eq_mul, ← hCcard, hCfin.encard_eq_coe_toFinset_card,
            ENat.toENNReal_coe]

variable [OpensMeasurableSpace X]

/-- **Curved-space volumetric covering ratio transfer (multiplicative form).** Given lower bounds
`m_lo` on closed `(ε / 2)`-balls centered in `B`, upper bounds `m_hi` on closed `ε`-balls centered
in `A` (with `m_hi ≠ 0` or finite covering number of `A`), and a thickening volume comparison
`μ (cthickening (ε / 2) B) ≤ R_vol * μ A`, the covering numbers satisfy
`coveringNumber ε B * m_lo ≤ R_vol * m_hi * coveringNumber ε A`. -/
theorem coveringNumber_mul_le_of_ball_measure_bounds {m_lo m_hi R_vol : ℝ≥0∞}
    (hlo : ∀ x ∈ B, m_lo ≤ μ (Metric.closedBall x (ε / 2)))
    (hhi : ∀ x ∈ A, μ (Metric.closedBall x ε) ≤ m_hi)
    (hvol : μ (Metric.cthickening ((ε : ℝ) / 2) B) ≤ R_vol * μ A)
    (hm_hi : m_hi ≠ 0 ∨ Metric.coveringNumber ε A ≠ ⊤) :
    (Metric.coveringNumber ε B : ℝ≥0∞) * m_lo ≤
      R_vol * m_hi * (Metric.coveringNumber ε A : ℝ≥0∞) := by
  calc (Metric.coveringNumber ε B : ℝ≥0∞) * m_lo
      ≤ μ (Metric.cthickening ((ε : ℝ) / 2) B) :=
        TauCeti.coveringNumber_mul_le_measure_cthickening hlo
    _ ≤ R_vol * ((Metric.coveringNumber ε A : ℝ≥0∞) * m_hi) :=
        hvol.trans (mul_le_mul_right
          (measure_le_coveringNumber_mul_of_measure_closedBall_le hhi hm_hi) R_vol)
    _ = R_vol * m_hi * (Metric.coveringNumber ε A : ℝ≥0∞) := by ring

/-- **Curved-space volumetric covering ratio transfer (quotient form).** Under the hypotheses of
`coveringNumber_mul_le_of_ball_measure_bounds` with `0 < m_lo < ∞`, the covering number of `B` is
bounded by `R_vol * (m_hi / m_lo) * coveringNumber ε A`. -/
theorem coveringNumber_le_of_ball_measure_bounds {m_lo m_hi R_vol : ℝ≥0∞}
    (hlo : ∀ x ∈ B, m_lo ≤ μ (Metric.closedBall x (ε / 2)))
    (hhi : ∀ x ∈ A, μ (Metric.closedBall x ε) ≤ m_hi)
    (hvol : μ (Metric.cthickening ((ε : ℝ) / 2) B) ≤ R_vol * μ A)
    (hm_lo₀ : m_lo ≠ 0) (hm_lo_top : m_lo ≠ ⊤)
    (hm_hi : m_hi ≠ 0 ∨ Metric.coveringNumber ε A ≠ ⊤) :
    (Metric.coveringNumber ε B : ℝ≥0∞) ≤
      R_vol * (m_hi / m_lo) * (Metric.coveringNumber ε A : ℝ≥0∞) := by
  have hmul := coveringNumber_mul_le_of_ball_measure_bounds hlo hhi hvol hm_hi
  rw [← ENNReal.le_div_iff_mul_le (.inl hm_lo₀) (.inl hm_lo_top)] at hmul
  exact hmul.trans_eq (by simp only [ENNReal.div_eq_inv_mul]; ring)

end MetricMeasureVolumetric

/-! ### Euclidean Volumetric Covering Bounds on Finite-Dimensional Normed Spaces -/

section NormedSpaceVolumetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Haar scaling of closed balls.** For any additive Haar measure `μ` on a finite-dimensional
real normed space `E`, every `x ∈ E`, and every `r ≥ 0`,
`μ (closedBall x r) = ENNReal.ofReal (r ^ finrank ℝ E) * μ (closedBall 0 1)`.
This handles `r = 0` and `finrank ℝ E = 0` uniformly. -/
theorem addHaar_closedBall_scaling (μ : Measure E) [μ.IsAddHaarMeasure] (x : E) {r : ℝ}
    (hr : 0 ≤ r) :
    μ (Metric.closedBall x r) =
      ENNReal.ofReal (r ^ Module.finrank ℝ E) * μ (Metric.closedBall 0 1) :=
  μ.addHaar_closedBall' x hr

private lemma addHaar_closedBall_zero_one_pos (μ : Measure E) [μ.IsAddHaarMeasure] :
    0 < μ (Metric.closedBall (0 : E) 1) := by
  rw [μ.addHaar_unitClosedBall_eq_addHaar_unitBall]; exact measure_ball_pos μ 0 zero_lt_one

private lemma addHaar_closedBall_zero_one_ne_top (μ : Measure E) [μ.IsAddHaarMeasure] :
    μ (Metric.closedBall (0 : E) 1) ≠ ⊤ := by
  rw [μ.addHaar_unitClosedBall_eq_addHaar_unitBall]; exact measure_ball_lt_top.ne

/-- **Euclidean volumetric covering lower bound.** On a finite-dimensional real normed space `E`
equipped with an additive Haar measure `μ`, for any `A : Set E` and `ε > 0`,
`ENNReal.ofReal ((1 / ε) ^ finrank ℝ E) * (μ A / μ (closedBall 0 1)) ≤ coveringNumber ε A`. -/
theorem normedSpace_volumetric_covering_lower (μ : Measure E) [μ.IsAddHaarMeasure] (A : Set E)
    {ε : ℝ≥0} (hε : 0 < ε) :
    ENNReal.ofReal ((1 / (ε : ℝ)) ^ Module.finrank ℝ E) * (μ A / μ (Metric.closedBall 0 1)) ≤
      (Metric.coveringNumber ε A : ℝ≥0∞) := by
  have hεr : 0 < (ε : ℝ) := NNReal.coe_pos.mpr hε
  have hpow_pos : 0 < (ε : ℝ) ^ Module.finrank ℝ E := pow_pos hεr _
  set M : ℝ≥0∞ := ENNReal.ofReal ((ε : ℝ) ^ Module.finrank ℝ E) * μ (Metric.closedBall 0 1)
  have hM₀ : M ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.mpr hpow_pos).ne'
    (addHaar_closedBall_zero_one_pos μ).ne'
  have hM_top : M ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (addHaar_closedBall_zero_one_ne_top μ)
  have hdiv : μ A / M ≤ (Metric.coveringNumber ε A : ℝ≥0∞) :=
    (ENNReal.div_le_iff_le_mul (.inl hM₀) (.inl hM_top)).mpr <|
      measure_le_coveringNumber_mul_of_measure_closedBall_le
        (fun x _ ↦ (μ.addHaar_closedBall' x hεr.le).le) (.inl hM₀)
  refine le_trans ?_ hdiv
  have hinv : ENNReal.ofReal ((1 / (ε : ℝ)) ^ Module.finrank ℝ E) =
      (ENNReal.ofReal ((ε : ℝ) ^ Module.finrank ℝ E))⁻¹ := by
    rw [one_div, inv_pow, ENNReal.ofReal_inv_of_pos hpow_pos]
  simp only [M, hinv, ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (.inl (ENNReal.ofReal_pos.mpr hpow_pos).ne') (.inl ENNReal.ofReal_ne_top)]
  ring_nf; exact le_rfl

/-- **Euclidean volumetric Minkowski-thickening covering upper bound.** On a finite-dimensional
real normed space `E` with an additive Haar measure `μ`, for any `A : Set E` and `ε > 0`, the
covering number `coveringNumber ε A` is at most
`ENNReal.ofReal ((2 / ε) ^ finrank ℝ E) * (μ (cthickening (ε / 2) A) / μ (closedBall 0 1))`. -/
theorem normedSpace_volumetric_covering_minkowski (μ : Measure E) [μ.IsAddHaarMeasure] (A : Set E)
    {ε : ℝ≥0} (hε : 0 < ε) :
    (Metric.coveringNumber ε A : ℝ≥0∞) ≤
      ENNReal.ofReal ((2 / (ε : ℝ)) ^ Module.finrank ℝ E) *
        (μ (Metric.cthickening ((ε : ℝ) / 2) A) / μ (Metric.closedBall 0 1)) := by
  have hhalf : 0 < (ε : ℝ) / 2 := half_pos (NNReal.coe_pos.mpr hε)
  have hpow_pos : 0 < ((ε : ℝ) / 2) ^ Module.finrank ℝ E := pow_pos hhalf _
  set m : ℝ≥0∞ := ENNReal.ofReal (((ε : ℝ) / 2) ^ Module.finrank ℝ E) * μ (Metric.closedBall 0 1)
  have hm₀ : m ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.mpr hpow_pos).ne'
    (addHaar_closedBall_zero_one_pos μ).ne'
  have hm_top : m ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (addHaar_closedBall_zero_one_ne_top μ)
  have hle := TauCeti.coveringNumber_mul_le_measure_cthickening
    (A := A) (ε := ε) (μ := μ) (m := m) fun x _ ↦ (μ.addHaar_closedBall' x hhalf.le).ge
  rw [← ENNReal.le_div_iff_mul_le (.inl hm₀) (.inl hm_top)] at hle
  refine hle.trans_eq ?_
  have hinv : (ENNReal.ofReal (((ε : ℝ) / 2) ^ Module.finrank ℝ E))⁻¹ =
      ENNReal.ofReal ((2 / (ε : ℝ)) ^ Module.finrank ℝ E) := by
    rw [← ENNReal.ofReal_inv_of_pos hpow_pos, ← inv_pow, inv_div]
  simp only [m, ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (.inl (ENNReal.ofReal_pos.mpr hpow_pos).ne') (.inl ENNReal.ofReal_ne_top),
    hinv]
  ring

/-- **Convex thickening inclusion into the closure.** If `A` is convex in a real normed space and
contains `closedBall x₀ ε` with `0 ≤ ε`, then the closed `(ε / 2)`-thickening of `A` is contained
in the `(3 / 2)`-homothety of `closure A` centered at `x₀`. -/
theorem cthickening_subset_three_halves_smul_closure_of_convex {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {A : Set F} {x₀ : F} {ε : ℝ} (hconv : Convex ℝ A)
    (hball : Metric.closedBall x₀ ε ⊆ A) (hε : 0 ≤ ε) :
    Metric.cthickening (ε / 2) A ⊆ (fun y ↦ x₀ + (3 / 2 : ℝ) • (y - x₀)) '' closure A := by
  intro z hz
  refine ⟨x₀ + (2 / 3 : ℝ) • (z - x₀), ?_, by module⟩
  rw [Metric.mem_closure_iff]; intro δ hδ
  have hinf : Metric.infDist z A ≤ ε / 2 :=
    ENNReal.toReal_le_of_le_ofReal (div_nonneg hε zero_le_two)
      (Metric.mem_cthickening_iff.mp hz)
  obtain ⟨a, haA, hza⟩ := (Metric.infDist_lt_iff ⟨x₀, hball (Metric.mem_closedBall_self hε)⟩).mp
    (lt_add_of_le_of_pos hinf (by positivity : (0 : ℝ) < (3 / 2) * δ))
  set u : F := z - a
  have hu_lt : ‖u‖ < ε / 2 + (3 / 2) * δ := by simpa [u, dist_eq_norm] using hza
  by_cases hle : 2 * ‖u‖ ≤ ε
  · refine ⟨x₀ + (2 / 3 : ℝ) • (z - x₀), ?_, by simpa using hδ⟩
    have hq : x₀ + (2 : ℝ) • u ∈ Metric.closedBall x₀ ε := by
      rwa [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_ofNat]
    have hcomb := hconv haA (hball hq) (a := 2 / 3) (b := 1 / 3)
      (by norm_num) (by norm_num) (by norm_num)
    rwa [show (2 / 3 : ℝ) • a + (1 / 3 : ℝ) • (x₀ + (2 : ℝ) • u) =
      x₀ + (2 / 3 : ℝ) • (z - x₀) by simp only [u]; module] at hcomb
  · push Not at hle
    have hu_pos : 0 < ‖u‖ := by linarith
    set t : ℝ := ε / (2 * ‖u‖)
    have ht1 : t < 1 := (div_lt_one (by positivity)).mpr hle
    set q : F := x₀ + (2 * t) • u
    have hq : q ∈ Metric.closedBall x₀ ε := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity)]
      exact (show 2 * t * ‖u‖ = ε by dsimp [t]; field_simp [hu_pos.ne']).le
    refine ⟨(2 / 3 : ℝ) • a + (1 / 3 : ℝ) • q,
      hconv haA (hball hq) (by norm_num) (by norm_num) (by norm_num), ?_⟩
    rw [dist_eq_norm, show x₀ + (2 / 3 : ℝ) • (z - x₀) - ((2 / 3 : ℝ) • a + (1 / 3 : ℝ) • q) =
      ((2 / 3 : ℝ) * (1 - t)) • u by simp only [q, u]; module, norm_smul,
      Real.norm_of_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr ht1.le))]
    have h1mt : (1 - t) * ‖u‖ = ‖u‖ - ε / 2 := by dsimp [t]; field_simp [hu_pos.ne']
    linarith

/-- **Convex thickening inclusion (closed convex sets).** If `A` is closed and convex in a real
normed space and contains `closedBall x₀ ε` with `0 ≤ ε`, then the closed `(ε / 2)`-thickening of
`A` is contained in the `(3 / 2)`-homothety of `A` centered at `x₀`. -/
theorem cthickening_subset_three_halves_smul_of_convex {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {A : Set F} {x₀ : F} {ε : ℝ} (hconv : Convex ℝ A) (hclosed : IsClosed A)
    (hball : Metric.closedBall x₀ ε ⊆ A) (hε : 0 ≤ ε) :
    Metric.cthickening (ε / 2) A ⊆ (fun y ↦ x₀ + (3 / 2 : ℝ) • (y - x₀)) '' A := by
  simpa only [hclosed.closure_eq] using
    cthickening_subset_three_halves_smul_closure_of_convex hconv hball hε

private lemma addHaar_cthickening_le_three_halves_pow_of_convex (μ : Measure E)
    [μ.IsAddHaarMeasure] {A : Set E} {x₀ : E} {ε : ℝ} (hconv : Convex ℝ A)
    (hball : Metric.closedBall x₀ ε ⊆ A) (hε : 0 ≤ ε) :
    μ (Metric.cthickening (ε / 2) A) ≤
      ENNReal.ofReal ((3 / 2 : ℝ) ^ Module.finrank ℝ E) * μ A := by
  have himg : (fun y ↦ x₀ + (3 / 2 : ℝ) • (y - x₀)) '' closure A =
      AffineMap.homothety x₀ (3 / 2 : ℝ) '' closure A := by
    ext z; simp [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, add_comm]
  have hcl : μ (closure A) = μ A := le_antisymm
    ((measure_mono fun x hx ↦ by
      by_cases hxA : x ∈ A
      · exact Or.inl hxA
      · exact Or.inr ⟨hx, fun hxin ↦ hxA (interior_subset hxin)⟩).trans
      ((measure_union_le A (frontier A)).trans_eq (by rw [hconv.addHaar_frontier μ, add_zero])))
    (measure_mono subset_closure)
  calc μ (Metric.cthickening (ε / 2) A)
      ≤ μ (AffineMap.homothety x₀ (3 / 2 : ℝ) '' closure A) := by
        rw [← himg]
        exact measure_mono (cthickening_subset_three_halves_smul_closure_of_convex hconv hball hε)
    _ = ENNReal.ofReal |(3 / 2 : ℝ) ^ Module.finrank ℝ E| * μ (closure A) :=
        Measure.addHaar_image_homothety μ x₀ (3 / 2 : ℝ) (closure A)
    _ = ENNReal.ofReal ((3 / 2 : ℝ) ^ Module.finrank ℝ E) * μ A := by
        rw [abs_of_nonneg (by positivity), hcl]

/-- **Euclidean volumetric covering upper bound for convex sets containing an `ε`-ball.**
If `A` is convex in a finite-dimensional real normed space `E` and contains `closedBall x₀ ε` for
some `x₀` and `ε > 0`, then
`coveringNumber ε A ≤ ENNReal.ofReal ((3 / ε) ^ finrank ℝ E) * (μ A / μ (closedBall 0 1))`. -/
theorem normedSpace_convex_covering_three_div (μ : Measure E) [μ.IsAddHaarMeasure] {A : Set E}
    {ε : ℝ≥0} (hconv : Convex ℝ A) (hball : ∃ x₀ : E, Metric.closedBall x₀ ε ⊆ A) (hε : 0 < ε) :
    (Metric.coveringNumber ε A : ℝ≥0∞) ≤
      ENNReal.ofReal ((3 / (ε : ℝ)) ^ Module.finrank ℝ E) * (μ A / μ (Metric.closedBall 0 1)) := by
  obtain ⟨x₀, hx₀⟩ := hball
  have hthick := addHaar_cthickening_le_three_halves_pow_of_convex μ hconv hx₀
    (NNReal.coe_pos.mpr hε).le
  refine (normedSpace_volumetric_covering_minkowski μ A hε).trans ?_
  calc ENNReal.ofReal ((2 / (ε : ℝ)) ^ Module.finrank ℝ E) *
          (μ (Metric.cthickening ((ε : ℝ) / 2) A) / μ (Metric.closedBall 0 1))
      ≤ ENNReal.ofReal ((2 / (ε : ℝ)) ^ Module.finrank ℝ E) *
          ((ENNReal.ofReal ((3 / 2 : ℝ) ^ Module.finrank ℝ E) * μ A) /
            μ (Metric.closedBall 0 1)) := by gcongr
    _ = (ENNReal.ofReal ((2 / (ε : ℝ)) ^ Module.finrank ℝ E) *
          ENNReal.ofReal ((3 / 2 : ℝ) ^ Module.finrank ℝ E)) *
          (μ A / μ (Metric.closedBall 0 1)) := by simp only [ENNReal.div_eq_inv_mul]; ring
    _ = ENNReal.ofReal ((3 / (ε : ℝ)) ^ Module.finrank ℝ E) *
          (μ A / μ (Metric.closedBall 0 1)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow,
          show (2 / (ε : ℝ)) * (3 / 2) = 3 / (ε : ℝ) by field_simp]

/-- **Euclidean convex covering ratio bound (`3 ^ d` transfer).** For sets `A, B ⊆ E` where `B` is
convex and contains a closed `ε`-ball (`ε > 0`), if `μ B ≤ R_vol * μ A`, then
`coveringNumber ε B ≤ ENNReal.ofReal (3 ^ finrank ℝ E) * R_vol * coveringNumber ε A`. -/
theorem normedSpace_convex_covering_ratio_three_pow (μ : Measure E) [μ.IsAddHaarMeasure]
    {A B : Set E} {ε : ℝ≥0} {R_vol : ℝ≥0∞} (hconv : Convex ℝ B)
    (hball : ∃ x₀ : E, Metric.closedBall x₀ ε ⊆ B) (hε : 0 < ε) (hvol : μ B ≤ R_vol * μ A) :
    (Metric.coveringNumber ε B : ℝ≥0∞) ≤
      ENNReal.ofReal ((3 : ℝ) ^ Module.finrank ℝ E) * R_vol *
        (Metric.coveringNumber ε A : ℝ≥0∞) := by
  obtain ⟨x₀, hx₀⟩ := hball
  have hεr : 0 < (ε : ℝ) := NNReal.coe_pos.mpr hε
  have hhalf : 0 < (ε : ℝ) / 2 := half_pos hεr
  have hB₀ : μ (Metric.closedBall (0 : E) 1) ≠ 0 := (addHaar_closedBall_zero_one_pos μ).ne'
  have hB_top : μ (Metric.closedBall (0 : E) 1) ≠ ⊤ := addHaar_closedBall_zero_one_ne_top μ
  set d := Module.finrank ℝ E
  set m_lo : ℝ≥0∞ := ENNReal.ofReal (((ε : ℝ) / 2) ^ d) * μ (Metric.closedBall 0 1)
  set m_hi : ℝ≥0∞ := ENNReal.ofReal ((ε : ℝ) ^ d) * μ (Metric.closedBall 0 1)
  have hthick : μ (Metric.cthickening ((ε : ℝ) / 2) B) ≤
      (ENNReal.ofReal ((3 / 2 : ℝ) ^ d) * R_vol) * μ A :=
    (addHaar_cthickening_le_three_halves_pow_of_convex μ hconv hx₀ hεr.le).trans
      ((mul_le_mul_right hvol _).trans_eq (mul_assoc _ _ _).symm)
  have htr := coveringNumber_le_of_ball_measure_bounds (μ := μ) (A := A) (B := B) (ε := ε)
    (m_lo := m_lo) (m_hi := m_hi) (R_vol := ENNReal.ofReal ((3 / 2 : ℝ) ^ d) * R_vol)
    (fun x _ ↦ (μ.addHaar_closedBall' x hhalf.le).ge)
    (fun x _ ↦ (μ.addHaar_closedBall' x hεr.le).le)
    hthick (mul_ne_zero (ENNReal.ofReal_pos.mpr (pow_pos hhalf d)).ne' hB₀)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB_top)
    (.inl (mul_ne_zero (ENNReal.ofReal_pos.mpr (pow_pos hεr d)).ne' hB₀))
  refine htr.trans_eq ?_
  have hratio : m_hi / m_lo = ENNReal.ofReal ((2 : ℝ) ^ d) := by
    simp only [m_hi, m_lo]
    rw [ENNReal.mul_div_mul_right _ _ hB₀ hB_top,
      ← ENNReal.ofReal_div_of_pos (pow_pos hhalf d), ← div_pow,
      show (ε : ℝ) / ((ε : ℝ) / 2) = 2 by field_simp]
  have h3 : ENNReal.ofReal ((3 / 2 : ℝ) ^ d) * ENNReal.ofReal ((2 : ℝ) ^ d) =
      ENNReal.ofReal ((3 : ℝ) ^ d) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]; norm_num
  rw [hratio, show ENNReal.ofReal ((3 / 2 : ℝ) ^ d) * R_vol * ENNReal.ofReal ((2 : ℝ) ^ d) =
    (ENNReal.ofReal ((3 / 2 : ℝ) ^ d) * ENNReal.ofReal ((2 : ℝ) ^ d)) * R_vol by ring, h3]

end NormedSpaceVolumetric

/-! ### Space-Form Ball Volume Factor and Nonpositive-Curvature Local Covering -/

section SpaceFormVolume

/-- The continuous extension of `u ↦ sinh u / u` at `0`, taking the value `1` at `0`. -/
@[expose] noncomputable def sinhDivId (u : ℝ) : ℝ :=
  if u = 0 then 1 else Real.sinh u / u

/-- Definitional unfolding of `MeasureTheory.sinhDivId`. -/
theorem sinhDivId_def (u : ℝ) :
    sinhDivId u = if u = 0 then 1 else Real.sinh u / u := rfl

/-- Evaluation of `sinhDivId` at `0`. -/
@[simp]
theorem sinhDivId_zero : sinhDivId 0 = 1 := by
  rw [sinhDivId_def, ite_eq_left rfl]

/-- Evaluation of `sinhDivId` away from `0`. -/
theorem sinhDivId_of_ne_zero {u : ℝ} (hu : u ≠ 0) : sinhDivId u = Real.sinh u / u := by
  rw [sinhDivId_def, ite_eq_right hu]

private lemma id_le_sinh_of_nonneg {u : ℝ} (hu : 0 ≤ u) : u ≤ Real.sinh u := by
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) u, HasDerivAt (fun t ↦ Real.sinh t - t) (Real.cosh x - 1) x :=
    fun x _ ↦ (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
  have hmono : MonotoneOn (fun t ↦ Real.sinh t - t) (Set.Icc 0 u) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      (Real.continuous_sinh.sub continuous_id).continuousOn
      (fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by rw [(hderiv x (interior_subset hx)).deriv]; linarith [Real.one_le_cosh x]
  have h0 := hmono (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu) hu
  simp only [Real.sinh_zero, sub_self] at h0; linarith

/-- `sinhDivId u ≥ 1` for every real `u`. -/
theorem one_le_sinhDivId (u : ℝ) : 1 ≤ sinhDivId u := by
  rcases lt_trichotomy u 0 with hneg | rfl | hpos
  · rw [sinhDivId_of_ne_zero hneg.ne,
      show Real.sinh u / u = Real.sinh (-u) / (-u) by rw [Real.sinh_neg, neg_div_neg_eq],
      one_le_div (neg_pos.mpr hneg)]
    exact id_le_sinh_of_nonneg (neg_pos.mpr hneg).le
  · simp
  · rw [sinhDivId_of_ne_zero hpos.ne', one_le_div hpos]
    exact id_le_sinh_of_nonneg hpos.le

private lemma sinh_le_mul_cosh_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    Real.sinh u ≤ u * Real.cosh u := by
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) u,
      HasDerivAt (fun t ↦ t * Real.cosh t - Real.sinh t) (x * Real.sinh x) x := fun x _ ↦
    (((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)).congr_deriv
      (by simp only [id_eq]; ring)
  have hmono : MonotoneOn (fun t ↦ t * Real.cosh t - Real.sinh t) (Set.Icc 0 u) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      ((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh).continuousOn
      (fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by
        rw [(hderiv x (interior_subset hx)).deriv]
        exact mul_nonneg (interior_subset hx).1 (Real.sinh_nonneg_iff.mpr (interior_subset hx).1)
  have h0 := hmono (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu) hu
  simp only [zero_mul, Real.sinh_zero, sub_self] at h0; linarith

/-- `sinhDivId` is monotone nondecreasing on `[0, ∞)`. -/
theorem monotoneOn_sinhDivId : MonotoneOn sinhDivId (Set.Ici (0 : ℝ)) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le (Set.mem_Ici.mp ha) with rfl | hapos
  · rw [sinhDivId_zero]; exact one_le_sinhDivId b
  · have hbpos : 0 < b := hapos.trans_le hab
    have hderiv : ∀ x ∈ Set.Icc a b,
        HasDerivAt (fun t ↦ Real.sinh t / t) ((x * Real.cosh x - Real.sinh x) / x ^ 2) x :=
      fun x hx ↦ ((Real.hasDerivAt_sinh x).div (hasDerivAt_id x)
        (hapos.trans_le hx.1).ne').congr_deriv (by simp only [id_eq, mul_one]; ring)
    have hmono : MonotoneOn (fun t ↦ Real.sinh t / t) (Set.Icc a b) :=
      monotoneOn_of_deriv_nonneg (convex_Icc a b)
        (Real.continuous_sinh.continuousOn.div continuous_id.continuousOn
          fun x hx ↦ (hapos.trans_le hx.1).ne')
        (fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        fun x hx ↦ by
          rw [(hderiv x (interior_subset hx)).deriv]
          exact div_nonneg
            (sub_nonneg.mpr (sinh_le_mul_cosh_of_nonneg (hapos.trans_le (interior_subset hx).1).le))
            (sq_nonneg x)
    rw [sinhDivId_of_ne_zero hapos.ne', sinhDivId_of_ne_zero hbpos.ne']
    exact hmono (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

/-- **Space-form radial ball volume factor.** Up to the `(n - 1)`-sphere surface area constant
`ω_{n - 1}`, the volume of a geodesic ball of radius `r ≥ 0` in the `n`-dimensional simply
connected space form of constant sectional curvature `κ` is
`∫ t in (0 : ℝ)..r, (TauCeti.curvatureSine κ t) ^ (n - 1)`. -/
@[expose] noncomputable def spaceFormBallVolFactor (κ : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..r, (TauCeti.curvatureSine κ t) ^ (n - 1)

/-- Definitional unfolding of `MeasureTheory.spaceFormBallVolFactor`. -/
theorem spaceFormBallVolFactor_def (κ : ℝ) (n : ℕ) (r : ℝ) :
    spaceFormBallVolFactor κ n r =
      ∫ t in (0 : ℝ)..r, (TauCeti.curvatureSine κ t) ^ (n - 1) := rfl

/-- The space-form ball volume factor vanishes at radius `0`. -/
@[simp]
theorem spaceFormBallVolFactor_zero (κ : ℝ) (n : ℕ) : spaceFormBallVolFactor κ n 0 = 0 := by
  rw [spaceFormBallVolFactor_def, intervalIntegral.integral_same]

private lemma continuous_curvatureSine_pow (κ : ℝ) (m : ℕ) :
    Continuous (fun t : ℝ ↦ (TauCeti.curvatureSine κ t) ^ m) :=
  (TauCeti.contDiff_curvatureSine κ).continuous.pow m

private lemma curvatureSine_nonneg_of_nonpos {κ t : ℝ} (hκ : κ ≤ 0) (ht : 0 ≤ t) :
    0 ≤ TauCeti.curvatureSine κ t := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · simp
  · exact (TauCeti.curvatureSine_pos htpos (fun h ↦ (hκ.not_gt h).elim)).le

private lemma curvatureSine_eq_mul_sinhDivId {k t : ℝ} (hk : 0 ≤ k) :
    TauCeti.curvatureSine (-k ^ 2) t = t * sinhDivId (k * t) := by
  rcases eq_or_lt_of_le hk with rfl | hkpos
  · simp
  · rw [TauCeti.curvatureSine_of_neg (by nlinarith : -k ^ 2 < 0), neg_neg, Real.sqrt_sq hk]
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · rw [sinhDivId_of_ne_zero (mul_ne_zero hkpos.ne' ht)]; field_simp [hkpos.ne', ht]

/-- Under nonpositive curvature `κ ≤ 0`, the space-form ball volume factor is strictly positive
for every radius `r > 0`. -/
theorem spaceFormBallVolFactor_pos {κ : ℝ} (hκ : κ ≤ 0) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    0 < spaceFormBallVolFactor κ n r :=
  intervalIntegral.integral_pos hr (continuous_curvatureSine_pow κ (n - 1)).continuousOn
    (fun _ ht ↦ pow_nonneg (curvatureSine_nonneg_of_nonpos hκ ht.1.le) _)
    ⟨r, right_mem_Icc.mpr hr.le,
      pow_pos (TauCeti.curvatureSine_pos hr (fun h ↦ (hκ.not_gt h).elim)) _⟩

/-- Under nonpositive curvature `κ ≤ 0`, the space-form ball volume factor is monotone in the
radius `r ≥ 0`. -/
theorem spaceFormBallVolFactor_mono {κ : ℝ} (hκ : κ ≤ 0) (n : ℕ) {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (h : r₁ ≤ r₂) :
    spaceFormBallVolFactor κ n r₁ ≤ spaceFormBallVolFactor κ n r₂ := by
  rw [spaceFormBallVolFactor_def, spaceFormBallVolFactor_def,
    ← intervalIntegral.integral_add_adjacent_intervals
      ((continuous_curvatureSine_pow κ (n - 1)).intervalIntegrable (μ := volume) 0 r₁)
      ((continuous_curvatureSine_pow κ (n - 1)).intervalIntegrable (μ := volume) r₁ r₂)]
  have hnn : 0 ≤ ∫ t in r₁..r₂, (TauCeti.curvatureSine κ t) ^ (n - 1) :=
    intervalIntegral.integral_nonneg h fun _ ht ↦
      pow_nonneg (curvatureSine_nonneg_of_nonpos hκ (hr₁.trans ht.1)) (n - 1)
  linarith

/-- Under nonpositive curvature, `spaceFormBallVolFactor` is antitone in the curvature parameter:
more negative curvature (`κ₁ ≤ κ₂ ≤ 0`) yields larger ball volume factors. -/
theorem spaceFormBallVolFactor_anti_curvature {κ₁ κ₂ : ℝ} (hκ : κ₁ ≤ κ₂) (hκ₂ : κ₂ ≤ 0)
    (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    spaceFormBallVolFactor κ₂ n r ≤ spaceFormBallVolFactor κ₁ n r := by
  refine intervalIntegral.integral_mono_on hr
    ((continuous_curvatureSine_pow κ₂ (n - 1)).intervalIntegrable 0 r)
    ((continuous_curvatureSine_pow κ₁ (n - 1)).intervalIntegrable 0 r) fun t ht ↦ ?_
  have hsq₁ : -(Real.sqrt (-κ₁)) ^ 2 = κ₁ := by
    rw [Real.sq_sqrt (neg_nonneg.mpr (hκ.trans hκ₂)), neg_neg]
  have hsq₂ : -(Real.sqrt (-κ₂)) ^ 2 = κ₂ := by
    rw [Real.sq_sqrt (neg_nonneg.mpr hκ₂), neg_neg]
  refine pow_le_pow_left₀ (curvatureSine_nonneg_of_nonpos hκ₂ ht.1) ?_ _
  rw [← hsq₂, ← hsq₁, curvatureSine_eq_mul_sinhDivId (Real.sqrt_nonneg _),
    curvatureSine_eq_mul_sinhDivId (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left
    (monotoneOn_sinhDivId (mul_nonneg (Real.sqrt_nonneg _) ht.1)
      (mul_nonneg (Real.sqrt_nonneg _) ht.1)
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (neg_le_neg hκ)) ht.1)) ht.1

/-- Flat space-form ball volume factor: for `κ = 0`, `1 ≤ n`, and every `r : ℝ`,
`spaceFormBallVolFactor 0 n r = r ^ n / n`. -/
theorem spaceFormBallVolFactor_flat {n : ℕ} (hn : 1 ≤ n) (r : ℝ) :
    spaceFormBallVolFactor 0 n r = r ^ n / n := by
  rw [spaceFormBallVolFactor_def, show (fun t : ℝ ↦ (TauCeti.curvatureSine 0 t) ^ (n - 1)) =
    fun t : ℝ ↦ t ^ (n - 1) by ext t; simp, integral_pow]
  have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
  rw [hn1, show ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) by exact_mod_cast hn1, zero_pow (by omega),
    sub_zero]

/-- Two-dimensional hyperbolic space-form ball volume factor: for `κ = -k ^ 2` with `0 < k`,
`n = 2`, and every `r : ℝ`,
`spaceFormBallVolFactor (-k ^ 2) 2 r = (Real.cosh (k * r) - 1) / k ^ 2`. -/
theorem spaceFormBallVolFactor_neg_two {k : ℝ} (hk : 0 < k) (r : ℝ) :
    spaceFormBallVolFactor (-k ^ 2) 2 r = (Real.cosh (k * r) - 1) / k ^ 2 := by
  rw [spaceFormBallVolFactor_def]
  have hneg : -k ^ 2 < 0 := by nlinarith
  simp_rw [show ∀ t : ℝ, (TauCeti.curvatureSine (-k ^ 2) t) ^ (2 - 1) = Real.sinh (k * t) / k from
    fun t ↦ by simp [TauCeti.curvatureSine_of_neg hneg, Real.sqrt_sq hk.le]]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) r,
      HasDerivAt (fun x ↦ Real.cosh (k * x) / k ^ 2) (Real.sinh (k * t) / k) t := fun t _ ↦
    (((hasDerivAt_id t).const_mul k).cosh.div_const (k ^ 2)).congr_deriv
      (by simp only [id_eq, mul_one]; field_simp [hk.ne'])
  have hint : IntervalIntegrable (fun t ↦ Real.sinh (k * t) / k) volume 0 r :=
    (Real.continuous_sinh.comp (continuous_const.mul continuous_id) |>.div_const k
      |>.intervalIntegrable 0 r)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_zero, Real.cosh_zero]; ring

/-- **Nonpositive-curvature volume-ratio comparison.** For `0 ≤ k`, `1 ≤ n`, and
`0 < r₁ ≤ r₂ ≤ R`, the ratio `spaceFormBallVolFactor (-k ^ 2) n r₂ / spaceFormBallVolFactor 0 n r₁`
is bounded by `(sinhDivId (k * R)) ^ (n - 1) * (r₂ / r₁) ^ n`. -/
theorem spaceFormBallVolFactor_div_le_of_nonpos {k : ℝ} (hk : 0 ≤ k) {n : ℕ} (hn : 1 ≤ n)
    {r₁ r₂ R : ℝ} (hr₁ : 0 < r₁) (h₁₂ : r₁ ≤ r₂) (h₂R : r₂ ≤ R) :
    spaceFormBallVolFactor (-k ^ 2) n r₂ / spaceFormBallVolFactor 0 n r₁ ≤
      (sinhDivId (k * R)) ^ (n - 1) * (r₂ / r₁) ^ n := by
  have hr₂ : 0 ≤ r₂ := (hr₁.trans_le h₁₂).le
  have hupper : spaceFormBallVolFactor (-k ^ 2) n r₂ ≤
      (sinhDivId (k * R)) ^ (n - 1) * spaceFormBallVolFactor 0 n r₂ := by
    rw [spaceFormBallVolFactor_def, spaceFormBallVolFactor_def,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hr₂
      ((continuous_curvatureSine_pow (-k ^ 2) (n - 1)).intervalIntegrable 0 r₂)
      (((continuous_curvatureSine_pow 0 (n - 1)).intervalIntegrable 0 r₂).const_mul _) fun t ht ↦ ?_
    rw [curvatureSine_eq_mul_sinhDivId hk, mul_pow, TauCeti.curvatureSine_zero_left, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by linarith [one_le_sinhDivId (k * t)])
        (monotoneOn_sinhDivId (mul_nonneg hk ht.1) (mul_nonneg hk (hr₂.trans h₂R))
          (mul_le_mul_of_nonneg_left (ht.2.trans h₂R) hk)) _)
      (pow_nonneg ht.1 _)
  have hpos₀ : 0 ≤ spaceFormBallVolFactor 0 n r₁ := (spaceFormBallVolFactor_pos le_rfl n hr₁).le
  refine (div_le_div_of_nonneg_right hupper hpos₀).trans_eq ?_
  rw [mul_div_assoc, spaceFormBallVolFactor_flat hn r₂, spaceFormBallVolFactor_flat hn r₁,
    div_div_div_cancel_right₀ (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < n).ne', div_pow]

/-- **Local polynomial ball covering from space-form ball volume bounds.** If a metric measure
space `(X, μ)` satisfies two-sided nonpositive-curvature space-form volume bounds
`c * spaceFormBallVolFactor (-k₁ ^ 2) n ρ ≤ μ (closedBall x ρ)` and
`μ (closedBall x ρ) ≤ c * spaceFormBallVolFactor (-k₂ ^ 2) n ρ`
for all `x ∈ X` and `0 < ρ ≤ 2 * R` (with `0 < c`, `0 ≤ k₁ ≤ k₂`, `1 ≤ n`), then for any subset
`S : Set X`, center `x₀ : X`, radius `0 < r ≤ R`, and scale `0 < ε ≤ r`, the covering number
`coveringNumber (Real.toNNReal ε) (S ∩ closedBall x₀ r)` is at most
`ENNReal.ofReal ((sinhDivId (k₂ * (2 * R))) ^ (n - 1) * 3 ^ n * (r / ε) ^ n)`. -/
theorem coveringNumber_inter_closedBall_le_poly {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} {c k₁ k₂ R : ℝ} {n : ℕ}
    (hc : 0 < c) (hk₁ : 0 ≤ k₁) (hk₁₂ : k₁ ≤ k₂) (hn : 1 ≤ n)
    (hlo : ∀ x : X, ∀ ρ : ℝ, 0 < ρ → ρ ≤ 2 * R →
      ENNReal.ofReal (c * spaceFormBallVolFactor (-k₁ ^ 2) n ρ) ≤ μ (Metric.closedBall x ρ))
    (hhi : ∀ x : X, ∀ ρ : ℝ, 0 < ρ → ρ ≤ 2 * R →
      μ (Metric.closedBall x ρ) ≤ ENNReal.ofReal (c * spaceFormBallVolFactor (-k₂ ^ 2) n ρ))
    (S : Set X) (x₀ : X) {r ε : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hε : 0 < ε) (hεr : ε ≤ r) :
    (Metric.coveringNumber (Real.toNNReal ε) (S ∩ Metric.closedBall x₀ r) : ℝ≥0∞) ≤
      ENNReal.ofReal ((sinhDivId (k₂ * (2 * R))) ^ (n - 1) * (3 : ℝ) ^ n * (r / ε) ^ n) := by
  have hk₂ : 0 ≤ k₂ := hk₁.trans hk₁₂
  set δ : ℝ≥0 := Real.toNNReal ε
  have hδ_coe : (δ : ℝ) = ε := Real.coe_toNNReal ε hε.le
  have hhalf_pos : 0 < ε / 2 := half_pos hε
  have hrad_pos : 0 < r + ε / 2 := by linarith
  have hrad_le : r + ε / 2 ≤ 2 * R := by linarith
  have hthick_sub : Metric.cthickening ((δ : ℝ) / 2) (S ∩ Metric.closedBall x₀ r) ⊆
      Metric.closedBall x₀ (r + ε / 2) := fun y hy ↦ by
    rw [hδ_coe] at hy
    have hinf : Metric.infDist y (Metric.closedBall x₀ r) ≤ ε / 2 :=
      ENNReal.toReal_le_of_le_ofReal hhalf_pos.le
        (Metric.mem_cthickening_iff.mp
          (Metric.cthickening_subset_of_subset (ε / 2) inter_subset_right hy))
    rw [Metric.mem_closedBall]
    refine le_of_forall_pos_lt_add fun η hη ↦ ?_
    obtain ⟨w, hw, hyw⟩ := (Metric.infDist_lt_iff ⟨x₀, Metric.mem_closedBall_self hr.le⟩).mp
      (lt_add_of_le_of_pos hinf hη)
    linarith [dist_triangle y w x₀, Metric.mem_closedBall.mp hw]
  have hv_lo_pos : 0 < c * spaceFormBallVolFactor (-k₁ ^ 2) n (ε / 2) :=
    mul_pos hc (spaceFormBallVolFactor_pos (by nlinarith) n hhalf_pos)
  set m_lo : ℝ≥0∞ := ENNReal.ofReal (c * spaceFormBallVolFactor (-k₁ ^ 2) n (ε / 2))
  have hpack : (Metric.coveringNumber δ (S ∩ Metric.closedBall x₀ r) : ℝ≥0∞) * m_lo ≤
      ENNReal.ofReal (c * spaceFormBallVolFactor (-k₂ ^ 2) n (r + ε / 2)) :=
    (TauCeti.coveringNumber_mul_le_measure_cthickening fun x _ ↦ by
      rw [hδ_coe]; exact hlo x (ε / 2) hhalf_pos (by linarith)).trans
      ((measure_mono hthick_sub).trans (hhi x₀ (r + ε / 2) hrad_pos hrad_le))
  rw [← ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.mpr hv_lo_pos).ne')
    (.inl ENNReal.ofReal_ne_top)] at hpack
  refine hpack.trans ?_
  rw [← ENNReal.ofReal_div_of_pos hv_lo_pos]
  refine ENNReal.ofReal_le_ofReal ?_
  have hdiv_le : (c * spaceFormBallVolFactor (-k₂ ^ 2) n (r + ε / 2)) /
      (c * spaceFormBallVolFactor (-k₁ ^ 2) n (ε / 2)) ≤
      spaceFormBallVolFactor (-k₂ ^ 2) n (r + ε / 2) / spaceFormBallVolFactor 0 n (ε / 2) := by
    rw [mul_div_mul_left _ _ hc.ne']
    exact div_le_div_of_nonneg_left
      (spaceFormBallVolFactor_pos (by nlinarith) n hrad_pos).le
      (spaceFormBallVolFactor_pos le_rfl n hhalf_pos)
      (spaceFormBallVolFactor_anti_curvature (by nlinarith) le_rfl n hhalf_pos.le)
  have hcomp := spaceFormBallVolFactor_div_le_of_nonpos hk₂ hn hhalf_pos
    (by linarith : ε / 2 ≤ r + ε / 2) hrad_le
  have hratio_le : (r + ε / 2) / (ε / 2) ≤ 3 * (r / ε) := by
    linarith [show (r + ε / 2) / (ε / 2) = 2 * (r / ε) + 1 by field_simp [hε.ne'],
      (one_le_div hε).mpr hεr]
  have hpow_le : ((r + ε / 2) / (ε / 2)) ^ n ≤ (3 : ℝ) ^ n * (r / ε) ^ n := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hratio_le n
  have hsinh_nn : 0 ≤ (sinhDivId (k₂ * (2 * R))) ^ (n - 1) :=
    pow_nonneg (by linarith [one_le_sinhDivId (k₂ * (2 * R))]) _
  linarith [hdiv_le.trans (hcomp.trans (mul_le_mul_of_nonneg_left hpow_le hsinh_nn))]

/-- **Curved-space covering-number ratio bound from pinched space-form ball volume bounds.**
On a pseudometric space `(X, μ)` where open sets are measurable, suppose `0 < c`, `0 < ε`,
`0 ≤ R_vol`, every `(ε / 2)`-ball centered in `B` has measure at least
`ENNReal.ofReal (c * spaceFormBallVolFactor (-k₁ ^ 2) n (ε / 2))`, every `ε`-ball centered in `A`
has measure at most `ENNReal.ofReal (c * spaceFormBallVolFactor (-k₂ ^ 2) n ε)`, and
`μ (cthickening (ε / 2) B) ≤ ENNReal.ofReal R_vol * μ A`. Then
`coveringNumber ε B ≤ ENNReal.ofReal (R_vol * (spaceFormBallVolFactor (-k₂ ^ 2) n ε /
spaceFormBallVolFactor (-k₁ ^ 2) n (ε / 2))) * coveringNumber ε A`. -/
theorem coveringNumber_ratio_of_spaceForm {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} {A B : Set X} {ε : ℝ≥0}
    {c k₁ k₂ R_vol : ℝ} {n : ℕ} (hc : 0 < c) (hε : 0 < ε) (hR : 0 ≤ R_vol)
    (hlo : ∀ x ∈ B, ENNReal.ofReal (c * spaceFormBallVolFactor (-k₁ ^ 2) n ((ε : ℝ) / 2)) ≤
      μ (Metric.closedBall x ((ε : ℝ) / 2)))
    (hhi : ∀ x ∈ A, μ (Metric.closedBall x (ε : ℝ)) ≤
      ENNReal.ofReal (c * spaceFormBallVolFactor (-k₂ ^ 2) n (ε : ℝ)))
    (hvol : μ (Metric.cthickening ((ε : ℝ) / 2) B) ≤ ENNReal.ofReal R_vol * μ A) :
    (Metric.coveringNumber ε B : ℝ≥0∞) ≤
      ENNReal.ofReal (R_vol * (spaceFormBallVolFactor (-k₂ ^ 2) n (ε : ℝ) /
        spaceFormBallVolFactor (-k₁ ^ 2) n ((ε : ℝ) / 2))) *
        (Metric.coveringNumber ε A : ℝ≥0∞) := by
  have hεr : 0 < (ε : ℝ) := NNReal.coe_pos.mpr hε
  have hm_lo_pos : 0 < c * spaceFormBallVolFactor (-k₁ ^ 2) n ((ε : ℝ) / 2) :=
    mul_pos hc (spaceFormBallVolFactor_pos (neg_nonpos.mpr (sq_nonneg k₁)) n (half_pos hεr))
  have hm_hi_pos : 0 < c * spaceFormBallVolFactor (-k₂ ^ 2) n (ε : ℝ) :=
    mul_pos hc (spaceFormBallVolFactor_pos (neg_nonpos.mpr (sq_nonneg k₂)) n hεr)
  refine (coveringNumber_le_of_ball_measure_bounds (μ := μ) (A := A) (B := B) (ε := ε)
    (R_vol := ENNReal.ofReal R_vol) hlo hhi hvol (ENNReal.ofReal_pos.mpr hm_lo_pos).ne'
    ENNReal.ofReal_ne_top (.inl (ENNReal.ofReal_pos.mpr hm_hi_pos).ne')).trans_eq ?_
  rw [← ENNReal.ofReal_div_of_pos hm_lo_pos, mul_div_mul_left _ _ hc.ne', ← ENNReal.ofReal_mul hR]

/-- **Scale-bounded curved-space covering-number ratio bound.** Under the hypotheses of
`coveringNumber_ratio_of_spaceForm` with `0 ≤ k₂`, `1 ≤ n`, and `(ε : ℝ) ≤ R`, the covering number
of `B` is at most `ENNReal.ofReal (R_vol * (sinhDivId (k₂ * R)) ^ (n - 1) * 2 ^ n) *
coveringNumber ε A`. -/
theorem coveringNumber_ratio_of_spaceForm_local {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} {A B : Set X} {ε : ℝ≥0}
    {c k₁ k₂ R R_vol : ℝ} {n : ℕ} (hc : 0 < c) (hk₂ : 0 ≤ k₂) (hn : 1 ≤ n)
    (hε : 0 < ε) (hεR : (ε : ℝ) ≤ R) (hR : 0 ≤ R_vol)
    (hlo : ∀ x ∈ B, ENNReal.ofReal (c * spaceFormBallVolFactor (-k₁ ^ 2) n ((ε : ℝ) / 2)) ≤
      μ (Metric.closedBall x ((ε : ℝ) / 2)))
    (hhi : ∀ x ∈ A, μ (Metric.closedBall x (ε : ℝ)) ≤
      ENNReal.ofReal (c * spaceFormBallVolFactor (-k₂ ^ 2) n (ε : ℝ)))
    (hvol : μ (Metric.cthickening ((ε : ℝ) / 2) B) ≤ ENNReal.ofReal R_vol * μ A) :
    (Metric.coveringNumber ε B : ℝ≥0∞) ≤
      ENNReal.ofReal (R_vol * (sinhDivId (k₂ * R)) ^ (n - 1) * (2 : ℝ) ^ n) *
        (Metric.coveringNumber ε A : ℝ≥0∞) := by
  have hεr : 0 < (ε : ℝ) := NNReal.coe_pos.mpr hε; have hhalf : 0 < (ε : ℝ) / 2 := half_pos hεr
  refine (coveringNumber_ratio_of_spaceForm hc hε hR hlo hhi hvol).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  have hdiv_le : spaceFormBallVolFactor (-k₂ ^ 2) n (ε : ℝ) /
        spaceFormBallVolFactor (-k₁ ^ 2) n ((ε : ℝ) / 2) ≤
      spaceFormBallVolFactor (-k₂ ^ 2) n (ε : ℝ) / spaceFormBallVolFactor 0 n ((ε : ℝ) / 2) :=
    div_le_div_of_nonneg_left (spaceFormBallVolFactor_pos (neg_nonpos.mpr (sq_nonneg k₂)) n hεr).le
      (spaceFormBallVolFactor_pos le_rfl n hhalf)
      (spaceFormBallVolFactor_anti_curvature (neg_nonpos.mpr (sq_nonneg k₁)) le_rfl n hhalf.le)
  have hcomp := spaceFormBallVolFactor_div_le_of_nonpos hk₂ hn hhalf
    (by linarith : (ε : ℝ) / 2 ≤ (ε : ℝ)) hεR
  rw [show (ε : ℝ) / ((ε : ℝ) / 2) = 2 by field_simp [hεr.ne']] at hcomp
  linarith [mul_le_mul_of_nonneg_left (hdiv_le.trans hcomp) hR]

end SpaceFormVolume

end MeasureTheory

/-! ### Borel Measurability on `PaperLib.Geometry.Hyperbolic.HyperboloidSpace` and Hyperbolic
  Plane Area Measure -/

namespace PaperLib.Geometry.Hyperbolic.HyperboloidSpace

/-- Canonical Borel measurable space on `PaperLib.Geometry.Hyperbolic.HyperboloidSpace E` induced
  by its intrinsic
hyperbolic metric topology. -/
noncomputable instance instMeasurableSpace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : MeasurableSpace (HyperboloidSpace E) := borel _

/-- `PaperLib.Geometry.Hyperbolic.HyperboloidSpace E` carries its Borel `σ`-algebra with respect
  to the hyperbolic
metric topology. -/
instance instBorelSpace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    BorelSpace (HyperboloidSpace E) := ⟨rfl⟩

end PaperLib.Geometry.Hyperbolic.HyperboloidSpace

namespace MeasureTheory

section HyperbolicPlaneArea

/-- Global spatial-projection homeomorphism `PaperLib.Geometry.Hyperbolic.HyperboloidSpace E ≃ₜ E`
  sending `p` to its
spatial coordinate `(p.toHyperboloid : ℝ × E).2`, with inverse
`x ↦ ofHyperboloid (Hyperboloid.parametrization x)`. -/
@[expose] noncomputable def hyperboloidSpatialHomeomorph (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E ≃ₜ E where
  toFun p := (p.toHyperboloid : ℝ × E).2
  invFun x := PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ofHyperboloid
    (TauCeti.Hyperboloid.parametrization x)
  left_inv p := by
    apply PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext
    rw [PaperLib.Geometry.Hyperbolic.HyperboloidSpace.toHyperboloid_ofHyperboloid,
      TauCeti.Hyperboloid.coe_parametrization]
    exact Prod.ext (by dsimp only; rw [← p.time_sq, Real.sqrt_sq p.time_pos.le]) rfl
  right_inv x := by
    dsimp only
    rw [PaperLib.Geometry.Hyperbolic.HyperboloidSpace.toHyperboloid_ofHyperboloid,
      TauCeti.Hyperboloid.coe_parametrization]
  continuous_toFun := by
    rw [Metric.continuous_iff]; intro p ε hε
    let t : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E → ℝ := fun r ↦ (r.toHyperboloid : ℝ ×
      E).1
    let s : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E → E := fun r ↦ (r.toHyperboloid : ℝ ×
      E).2
    let o : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E :=
      PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin
    set M := 2 * t p * Real.cosh (dist o p + 1) + 1
    have hM_pos : 0 < M := by
      have := p.time_pos; have := Real.cosh_pos (dist o p + 1); positivity
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
      (Real.continuous_cosh.continuousAt (x := 0)) (ε ^ 2 / M) (by positivity)
    refine ⟨min δ 1, lt_min hδ_pos zero_lt_one, fun q hq ↦ ?_⟩
    have hq1_le : t q ≤ Real.cosh (dist o p + 1) := by
      rw [show t q = Real.cosh (dist o q) from
        (PaperLib.Geometry.Hyperbolic.HyperboloidSpace.cosh_dist_origin_left q).symm,
          Real.cosh_le_cosh,
        abs_of_nonneg dist_nonneg, abs_of_nonneg (by positivity)]
      linarith [dist_triangle o p q, dist_comm p q, lt_of_lt_of_le hq (min_le_right _ _)]
    have hid := TauCeti.Hyperboloid.time_mul_sq_sub_one_add_inner_sq p.toHyperboloid q.toHyperboloid
    have hcs := real_inner_mul_inner_self_le (s p) (s q)
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hcs
    have hcosh_pq : Real.cosh (dist q p) = t p * t q - ⟪s p, s q⟫_ℝ := by
      rw [dist_comm, PaperLib.Geometry.Hyperbolic.HyperboloidSpace.cosh_dist,
        TauCeti.lorentzForm_apply]; ring
    have hnorm_sq : ‖s q - s p‖ ^ 2 ≤ 2 * t p * t q * (Real.cosh (dist q p) - 1) := by
      rw [norm_sub_rev]
      nlinarith [sq_nonneg (Real.cosh (dist q p) - 1), Real.one_le_cosh (dist q p)]
    have hcosh_lt : Real.cosh (dist q p) - 1 < ε ^ 2 / M := by
      have h := hδ (show dist (dist q p) 0 < δ by
        simpa [Real.dist_eq, abs_of_nonneg (dist_nonneg (x := q) (y := p))] using
          lt_of_lt_of_le hq (min_le_left _ _))
      simpa only [Real.dist_eq, Real.cosh_zero,
        abs_of_nonneg (sub_nonneg.mpr (Real.one_le_cosh (dist q p)))] using h
    have hcoeff : 2 * t p * t q ≤ M := by
      have := mul_le_mul_of_nonneg_left hq1_le (by linarith [p.time_pos] : 0 ≤ 2 * t p); linarith
    exact (sq_lt_sq₀ dist_nonneg hε.le).mp <| by
      rw [dist_eq_norm]
      have := hnorm_sq.trans (mul_le_mul_of_nonneg_right hcoeff
        (sub_nonneg.mpr (Real.one_le_cosh _)))
      have := (mul_lt_mul_of_pos_left hcosh_lt hM_pos).trans_eq (mul_div_cancel₀ _ hM_pos.ne')
      linarith
  continuous_invFun := by
    rw [Metric.continuous_iff]; intro x ε hε
    refine ⟨ε / 2, half_pos hε, fun y hy ↦ ?_⟩
    set d := dist (PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ofHyperboloid
      (TauCeti.Hyperboloid.parametrization y))
      (PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ofHyperboloid
        (TauCeti.Hyperboloid.parametrization x))
    let fx := Real.sqrt (1 + ‖x‖ ^ 2); let fy := Real.sqrt (1 + ‖y‖ ^ 2)
    have hq : d ^ 2 / 4 ≤ Real.cosh d - 1 := by
      have h1 := Real.sum_le_exp_of_nonneg (abs_nonneg d) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
        pow_zero, pow_one, Nat.cast_one, div_one, zero_add, sq_abs] at h1
      rw [← Real.cosh_abs, Real.cosh_eq]; linarith [Real.add_one_le_exp (-|d|)]
    have hcosh : Real.cosh d = fy * fx - ⟪y, x⟫_ℝ := by
      rw [PaperLib.Geometry.Hyperbolic.HyperboloidSpace.cosh_dist,
        PaperLib.Geometry.Hyperbolic.HyperboloidSpace.toHyperboloid_ofHyperboloid,
        PaperLib.Geometry.Hyperbolic.HyperboloidSpace.toHyperboloid_ofHyperboloid,
        TauCeti.Hyperboloid.coe_parametrization, TauCeti.Hyperboloid.coe_parametrization,
        TauCeti.lorentzForm_apply]; ring
    have hident : 2 * (Real.cosh d - 1) = ‖y - x‖ ^ 2 - (fy - fx) ^ 2 := by
      rw [hcosh, norm_sub_sq_real]
      have := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + ‖y‖ ^ 2)
      have := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + ‖x‖ ^ 2); nlinarith
    rw [dist_eq_norm] at hy
    have := (sq_lt_sq₀ (norm_nonneg _) (half_pos hε).le).mpr hy
    exact (sq_lt_sq₀ dist_nonneg hε.le).mp <| by nlinarith [sq_nonneg (fy - fx)]

/-- Forward evaluation of `MeasureTheory.hyperboloidSpatialHomeomorph`. -/
@[simp]
theorem hyperboloidSpatialHomeomorph_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E) :
    hyperboloidSpatialHomeomorph E p = (p.toHyperboloid : ℝ × E).2 := rfl

/-- Inverse evaluation of `MeasureTheory.hyperboloidSpatialHomeomorph`. -/
@[simp]
theorem hyperboloidSpatialHomeomorph_symm_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : E) :
    (hyperboloidSpatialHomeomorph E).symm x =
      PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ofHyperboloid
        (TauCeti.Hyperboloid.parametrization x) := rfl

/-- Ambient Minkowski coordinates of `(hyperboloidSpatialHomeomorph E).symm x`. -/
theorem val_hyperboloidSpatialHomeomorph_symm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : E) :
    (((hyperboloidSpatialHomeomorph E).symm x).toHyperboloid : ℝ × E) =
      (Real.sqrt (1 + ‖x‖ ^ 2), x) := by
  rw [hyperboloidSpatialHomeomorph_symm_apply,
    PaperLib.Geometry.Hyperbolic.HyperboloidSpace.toHyperboloid_ofHyperboloid,
      TauCeti.Hyperboloid.coe_parametrization]

/-- Canonical spatial-coordinate measurable equivalence between the hyperbolic plane
`PaperLib.Geometry.Hyperbolic.HyperboloidSpace (EuclideanSpace ℝ (Fin 2))` and `EuclideanSpace ℝ
  (Fin 2)`. -/
@[expose] noncomputable def hyperboloidPlaneSpatialEquiv :
    PaperLib.Geometry.Hyperbolic.HyperboloidSpace (EuclideanSpace ℝ (Fin 2)) ≃ᵐ EuclideanSpace ℝ
      (Fin 2) :=
  (hyperboloidSpatialHomeomorph (EuclideanSpace ℝ (Fin 2))).toMeasurableEquiv

/-- Definitional unfolding of `MeasureTheory.hyperboloidPlaneSpatialEquiv`. -/
theorem hyperboloidPlaneSpatialEquiv_def :
    hyperboloidPlaneSpatialEquiv =
      (hyperboloidSpatialHomeomorph (EuclideanSpace ℝ (Fin 2))).toMeasurableEquiv := rfl

/-- Forward evaluation of `MeasureTheory.hyperboloidPlaneSpatialEquiv`. -/
@[simp]
theorem hyperboloidPlaneSpatialEquiv_apply
    (p : PaperLib.Geometry.Hyperbolic.HyperboloidSpace (EuclideanSpace ℝ (Fin 2))) :
    hyperboloidPlaneSpatialEquiv p = (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin 2)).2 := rfl

/-- Inverse evaluation of `MeasureTheory.hyperboloidPlaneSpatialEquiv`. -/
@[simp]
theorem hyperboloidPlaneSpatialEquiv_symm_apply (x : EuclideanSpace ℝ (Fin 2)) :
    hyperboloidPlaneSpatialEquiv.symm x =
      PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ofHyperboloid
        (TauCeti.Hyperboloid.parametrization x) := rfl

/-- Ambient Minkowski coordinates of `hyperboloidPlaneSpatialEquiv.symm x`. -/
theorem val_hyperboloidPlaneSpatialEquiv_symm (x : EuclideanSpace ℝ (Fin 2)) :
    ((hyperboloidPlaneSpatialEquiv.symm x).toHyperboloid :
      ℝ × EuclideanSpace ℝ (Fin 2)) = (Real.sqrt (1 + ‖x‖ ^ 2), x) :=
  val_hyperboloidSpatialHomeomorph_symm x

/-- **Riemannian hyperbolic area measure** on `PaperLib.Geometry.Hyperbolic.HyperboloidSpace
  (EuclideanSpace ℝ (Fin 2))`,
defined by pushing forward the density `(1 / √(1 + ‖x‖²)) d x` on `EuclideanSpace ℝ (Fin 2)` along
`hyperboloidPlaneSpatialEquiv.symm`. -/
@[expose] noncomputable def hyperbolicAreaMeasure :
    Measure (PaperLib.Geometry.Hyperbolic.HyperboloidSpace (EuclideanSpace ℝ (Fin 2))) :=
  (volume.withDensity fun x : EuclideanSpace ℝ (Fin 2) ↦
    ENNReal.ofReal (1 / Real.sqrt (1 + ‖x‖ ^ 2))).map hyperboloidPlaneSpatialEquiv.symm

/-- Definitional unfolding of `MeasureTheory.hyperbolicAreaMeasure`. -/
theorem hyperbolicAreaMeasure_def :
    hyperbolicAreaMeasure =
      (volume.withDensity fun x : EuclideanSpace ℝ (Fin 2) ↦
        ENNReal.ofReal (1 / Real.sqrt (1 + ‖x‖ ^ 2))).map hyperboloidPlaneSpatialEquiv.symm := rfl

private lemma preimage_closedBall_origin_hyperboloidPlane {ρ : ℝ} (hρ : 0 ≤ ρ) :
    hyperboloidPlaneSpatialEquiv.symm ⁻¹'
      Metric.closedBall (PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin :
        PaperLib.Geometry.Hyperbolic.HyperboloidSpace (EuclideanSpace ℝ (Fin 2))) ρ =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sinh ρ) := by
  ext x; simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right]
  let o : PaperLib.Geometry.Hyperbolic.HyperboloidSpace (EuclideanSpace ℝ (Fin 2)) :=
    PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin
  have hcosh :
      Real.cosh (dist (hyperboloidPlaneSpatialEquiv.symm x) o) = Real.sqrt (1 + ‖x‖ ^ 2) := by
    rw [dist_comm, PaperLib.Geometry.Hyperbolic.HyperboloidSpace.cosh_dist_origin_left,
      val_hyperboloidPlaneSpatialEquiv_symm]
  rw [show (dist (hyperboloidPlaneSpatialEquiv.symm x) o ≤ ρ) ↔
      Real.sqrt (1 + ‖x‖ ^ 2) ≤ Real.cosh ρ by
    rw [← hcosh, Real.cosh_le_cosh, abs_of_nonneg dist_nonneg, abs_of_nonneg hρ],
    ← sq_le_sq₀ (Real.sqrt_nonneg _) (Real.cosh_pos ρ).le, Real.sq_sqrt (by positivity),
    ← sq_le_sq₀ (norm_nonneg x) (Real.sinh_nonneg_iff.mpr hρ)]
  have := Real.cosh_sq_sub_sinh_sq ρ; constructor <;> intro h <;> linarith

private noncomputable def euclideanFinTwoProdEquiv : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma measurePreserving_euclideanFinTwoProdEquiv :
    MeasurePreserving euclideanFinTwoProdEquiv volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
    (volume_preserving_finTwoArrow ℝ)

private lemma norm_sq_euclideanFinTwoProdEquiv_symm (q : ℝ × ℝ) :
    ‖euclideanFinTwoProdEquiv.symm q‖ ^ 2 = q.1 ^ 2 + q.2 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [euclideanFinTwoProdEquiv, MeasurableEquiv.finTwoArrow]

private lemma norm_polarCoord_symm_sq (p : ℝ × ℝ) :
    (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
  dsimp [polarCoord]; linear_combination p.1 ^ 2 * Real.cos_sq_add_sin_sq p.2

/-- **Exact area of origin-centered geodesic balls in the hyperbolic plane.** For every `0 ≤ ρ`,
`hyperbolicAreaMeasure (closedBall origin ρ) =
ENNReal.ofReal (2 * π * spaceFormBallVolFactor (-1) 2 ρ)`. -/
theorem hyperbolicAreaMeasure_closedBall_origin {ρ : ℝ} (hρ : 0 ≤ ρ) :
    hyperbolicAreaMeasure (Metric.closedBall PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin
      ρ) =
      ENNReal.ofReal (2 * Real.pi * spaceFormBallVolFactor (-1) 2 ρ) := by
  have hfactor : spaceFormBallVolFactor (-1) 2 ρ = Real.cosh ρ - 1 := by
    have h := spaceFormBallVolFactor_neg_two (k := 1) zero_lt_one ρ; norm_num at h; exact h
  rw [hyperbolicAreaMeasure_def, hyperboloidPlaneSpatialEquiv.symm.map_apply,
    preimage_closedBall_origin_hyperboloidPlane hρ, withDensity_apply _ measurableSet_closedBall,
    hfactor]
  rcases eq_or_lt_of_le hρ with rfl | hρ_pos
  · simp only [Real.sinh_zero, Real.cosh_zero, sub_self, mul_zero, ENNReal.ofReal_zero,
      Metric.closedBall_zero]; exact setLIntegral_measure_zero _ _ (by simp)
  · set S := Real.sinh ρ; have hS_pos : 0 < S := Real.sinh_pos_iff.mpr hρ_pos
    let D : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ S ^ 2}
    let g : ℝ × ℝ → ℝ≥0∞ :=
      D.indicator fun q ↦ ENNReal.ofReal (1 / Real.sqrt (1 + (q.1 ^ 2 + q.2 ^ 2)))
    have hstep1 : (∫⁻ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) S,
        ENNReal.ofReal (1 / Real.sqrt (1 + ‖x‖ ^ 2)) ∂volume) = ∫⁻ q : ℝ × ℝ, g q ∂volume := by
      rw [← lintegral_indicator measurableSet_closedBall,
        ← measurePreserving_euclideanFinTwoProdEquiv.symm.lintegral_comp_emb
          euclideanFinTwoProdEquiv.symm.measurableEmbedding]
      refine lintegral_congr fun q ↦ ?_
      have hmem : euclideanFinTwoProdEquiv.symm q ∈
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) S ↔ q ∈ D := by
        rw [Metric.mem_closedBall, dist_zero_right, mem_ofPred_eq,
          ← sq_le_sq₀ (norm_nonneg _) hS_pos.le, norm_sq_euclideanFinTwoProdEquiv_symm]
      by_cases hq : q ∈ D
      · simp [g, hq, hmem.mpr hq, norm_sq_euclideanFinTwoProdEquiv_symm]
      · simp [g, hq, mt hmem.mp hq]
    rw [hstep1, ← lintegral_comp_polarCoord_symm]
    let fR : ℝ → ℝ≥0∞ :=
      (Ioc (0 : ℝ) S).indicator fun r ↦ ENNReal.ofReal (r / Real.sqrt (1 + r ^ 2))
    let fΘ : ℝ → ℝ≥0∞ := (Ioo (-Real.pi) Real.pi).indicator fun _ ↦ (1 : ℝ≥0∞)
    have htarget : ∀ p ∈ polarCoord.target,
        ENNReal.ofReal p.1 • g (polarCoord.symm p) = fR p.1 * fΘ p.2 := by
      rintro ⟨r, θ⟩ ⟨hr, hθ⟩
      have hr0 : 0 < r := hr; have hθ0 : θ ∈ Ioo (-Real.pi) Real.pi := hθ
      have hrad : (polarCoord.symm (r, θ) : ℝ × ℝ) ∈ D ↔ r ≤ S := by
        rw [mem_ofPred_eq, norm_polarCoord_symm_sq, sq_le_sq₀ hr0.le hS_pos.le]
      dsimp only [fΘ]; rw [smul_eq_mul, Set.indicator_of_mem hθ0, mul_one]
      by_cases hrS : r ≤ S
      · dsimp only [g, fR]
        rw [Set.indicator_of_mem (hrad.mpr hrS), Set.indicator_of_mem (⟨hr0, hrS⟩ : r ∈ Ioc 0 S),
          norm_polarCoord_symm_sq, ← ENNReal.ofReal_mul hr0.le, mul_one_div]
      · dsimp only [g, fR]
        rw [Set.indicator_of_notMem (mt hrad.mp hrS),
          Set.indicator_of_notMem (fun h : r ∈ Ioc 0 S ↦ hrS h.2), mul_zero]
    rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet htarget,
      ← lintegral_indicator polarCoord.open_target.measurableSet]
    have hind : polarCoord.target.indicator (fun p : ℝ × ℝ ↦ fR p.1 * fΘ p.2) =
        fun p : ℝ × ℝ ↦ fR p.1 * fΘ p.2 := by
      ext ⟨r, θ⟩; by_cases h : (r, θ) ∈ polarCoord.target
      · exact Set.indicator_of_mem h _
      · rw [Set.indicator_of_notMem h]
        by_cases hr : r ∈ Ioc (0 : ℝ) S
        · dsimp only [fΘ]; rw [Set.indicator_of_notMem (fun hθ ↦ h ⟨hr.1, hθ⟩), mul_zero]
        · dsimp only [fR]; rw [Set.indicator_of_notMem hr, zero_mul]
    have hf_cont : Continuous (fun r : ℝ ↦ r / Real.sqrt (1 + r ^ 2)) :=
      continuous_id.div (Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2)))
        fun x ↦ (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 1 + x ^ 2)).ne'
    have hmeas1 : Measurable fR :=
      (ENNReal.continuous_ofReal.comp hf_cont).measurable.indicator measurableSet_Ioc
    rw [hind]
    change ∫⁻ p : ℝ × ℝ, fR p.1 * fΘ p.2 ∂(volume.prod volume) = _
    rw [lintegral_prod_mul hmeas1.aemeasurable
      (measurable_const.indicator measurableSet_Ioo).aemeasurable]
    dsimp only [fR, fΘ]
    rw [lintegral_indicator measurableSet_Ioc, lintegral_indicator measurableSet_Ioo,
      setLIntegral_one, Real.volume_Ioo, sub_neg_eq_add, ← two_mul]
    have hr_int : (∫⁻ r in Ioc (0 : ℝ) S, ENNReal.ofReal (r / Real.sqrt (1 + r ^ 2)) ∂volume) =
        ENNReal.ofReal (Real.cosh ρ - 1) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hf_cont.intervalIntegrable 0 S).1,
        ← intervalIntegral.integral_of_le hS_pos.le]
      · congr 1
        have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) S,
            HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 + x ^ 2)) (r / Real.sqrt (1 + r ^ 2)) r := by
          intro r _; have hpos : (0 : ℝ) < 1 + r ^ 2 := by positivity
          have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * r) r := by
            simpa [mul_comm] using (hasDerivAt_pow 2 r).const_add (1 : ℝ)
          exact (h1.sqrt hpos.ne').congr_deriv (by ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hf_cont.intervalIntegrable 0 S),
          show 1 + S ^ 2 = Real.cosh ρ ^ 2 by dsimp [S]; linarith [Real.cosh_sq_sub_sinh_sq ρ],
          Real.sqrt_sq (Real.cosh_pos ρ).le]; simp
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        exact div_nonneg hr.1.le (Real.sqrt_nonneg _)
    rw [hr_int, ← ENNReal.ofReal_mul (sub_nonneg.mpr (Real.one_le_cosh ρ)), mul_comm]

private noncomputable def planeBoostAlongFirstCLM (α : ℝ) :
    (ℝ × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 2) :=
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let fst := ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2))
  let snd := ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2))
  (Real.cosh α • fst + Real.sinh α • (innerSL ℝ e₀).comp snd).prod
    ((Real.sinh α • fst + Real.cosh α • (innerSL ℝ e₀).comp snd).smulRight e₀ +
      ((innerSL ℝ e₁).comp snd).smulRight e₁)

private lemma planeBoostAlongFirstCLM_apply (α : ℝ) (v : ℝ × EuclideanSpace ℝ (Fin 2)) :
    (planeBoostAlongFirstCLM α v).1 = Real.cosh α * v.1 + Real.sinh α * v.2 0 ∧
    (planeBoostAlongFirstCLM α v).2 0 = Real.sinh α * v.1 + Real.cosh α * v.2 0 ∧
    (planeBoostAlongFirstCLM α v).2 1 = v.2 1 := by
  simp [planeBoostAlongFirstCLM, EuclideanSpace.inner_single_left]

private lemma planeBoostAlongFirstCLM_minkowskiNormSq (α : ℝ) (v : ℝ × EuclideanSpace ℝ (Fin 2)) :
    TauCeti.minkowskiNormSq (planeBoostAlongFirstCLM α v) = TauCeti.minkowskiNormSq v := by
  obtain ⟨ht, hx0, hx1⟩ := planeBoostAlongFirstCLM_apply α v
  rw [TauCeti.minkowskiNormSq_def, TauCeti.minkowskiNormSq_def, PiLp.norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two, ht, hx0, hx1]
  simp only [Real.norm_eq_abs, sq_abs]
  linear_combination (v.1 ^ 2 - v.2 0 ^ 2) * Real.cosh_sq_sub_sinh_sq α

private lemma planeBoostAlongFirstCLM_futureCone (α : ℝ) :
    MapsTo (planeBoostAlongFirstCLM α) (TauCeti.futureCone (EuclideanSpace ℝ (Fin 2)))
      (TauCeti.futureCone (EuclideanSpace ℝ (Fin 2))) := by
  intro v hv
  have hmink : 0 < TauCeti.minkowskiNormSq (planeBoostAlongFirstCLM α v) := by
    rw [planeBoostAlongFirstCLM_minkowskiNormSq α v]; exact TauCeti.minkowskiNormSq_pos hv
  rw [TauCeti.mem_futureCone] at hv ⊢
  obtain ⟨ht, _, _⟩ := planeBoostAlongFirstCLM_apply α v
  have hv0_le : |v.2 0| ≤ ‖v.2‖ := by
    have hsq : v.2 0 ^ 2 ≤ ‖v.2‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]; linarith [sq_nonneg (v.2 1)]
    exact (sq_le_sq.mp (by simpa [sq_abs] using hsq)).trans_eq (abs_of_nonneg (norm_nonneg _))
  have hsh_lt : |Real.sinh α| < Real.cosh α :=
    (sq_lt_sq.mp (by linarith [Real.cosh_sq_sub_sinh_sq α])).trans_eq (abs_of_pos (Real.cosh_pos α))
  have hprod : |Real.sinh α * v.2 0| < Real.cosh α * v.1 := by
    rw [abs_mul]; exact mul_lt_mul'' hsh_lt (hv0_le.trans_lt hv) (abs_nonneg _) (abs_nonneg _)
  have hfst_pos : 0 < (planeBoostAlongFirstCLM α v).1 := by
    rw [ht]; linarith [neg_abs_le (Real.sinh α * v.2 0)]
  rw [TauCeti.minkowskiNormSq_def, sub_pos] at hmink
  exact (sq_lt_sq₀ (norm_nonneg _) hfst_pos.le).mp hmink

private lemma planeBoostAlongFirstCLM_comp_neg (α : ℝ) (v : ℝ × EuclideanSpace ℝ (Fin 2)) :
    planeBoostAlongFirstCLM (-α) (planeBoostAlongFirstCLM α v) = v := by
  obtain ⟨ht, hx0, hx1⟩ := planeBoostAlongFirstCLM_apply α v
  obtain ⟨ht', hx0', hx1'⟩ := planeBoostAlongFirstCLM_apply (-α) (planeBoostAlongFirstCLM α v)
  rw [ht, hx0, Real.cosh_neg, Real.sinh_neg] at ht' hx0'; rw [hx1] at hx1'
  refine Prod.ext (by linear_combination ht' + v.1 * Real.cosh_sq_sub_sinh_sq α) ?_
  ext i; fin_cases i
  · change (planeBoostAlongFirstCLM (-α) (planeBoostAlongFirstCLM α v)).2 0 = v.2 0
    linear_combination hx0' + v.2 0 * Real.cosh_sq_sub_sinh_sq α
  · exact hx1'

private noncomputable def planeBoostIso (α : ℝ) :
    PaperLib.Geometry.Hyperbolic.HyperboloidSpace (EuclideanSpace ℝ (Fin 2)) ≃ᵢ
      PaperLib.Geometry.Hyperbolic.HyperboloidSpace (EuclideanSpace ℝ (Fin 2)) where
  toFun := PaperLib.Geometry.Hyperbolic.HyperboloidSpace.lorentzIsometry
    (planeBoostAlongFirstCLM_minkowskiNormSq α) (planeBoostAlongFirstCLM_futureCone α)
  invFun := PaperLib.Geometry.Hyperbolic.HyperboloidSpace.lorentzIsometry
    (planeBoostAlongFirstCLM_minkowskiNormSq (-α)) (planeBoostAlongFirstCLM_futureCone (-α))
  left_inv _ := PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext <| by
    rw [PaperLib.Geometry.Hyperbolic.HyperboloidSpace.val_lorentzIsometry,
      PaperLib.Geometry.Hyperbolic.HyperboloidSpace.val_lorentzIsometry]; exact
        planeBoostAlongFirstCLM_comp_neg α _
  right_inv _ := PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext <| by
    rw [PaperLib.Geometry.Hyperbolic.HyperboloidSpace.val_lorentzIsometry,
      PaperLib.Geometry.Hyperbolic.HyperboloidSpace.val_lorentzIsometry]
    simpa only [neg_neg] using planeBoostAlongFirstCLM_comp_neg (-α) _
  isometry_toFun := PaperLib.Geometry.Hyperbolic.HyperboloidSpace.isometry_lorentzIsometry _ _

private lemma val_planeBoostIso (α : ℝ) (p : PaperLib.Geometry.Hyperbolic.HyperboloidSpace
  (EuclideanSpace ℝ (Fin 2))) :
    ((planeBoostIso α p).toHyperboloid : ℝ × EuclideanSpace ℝ (Fin 2)) =
      planeBoostAlongFirstCLM α p.toHyperboloid :=
  PaperLib.Geometry.Hyperbolic.HyperboloidSpace.val_lorentzIsometry _ _ p

private noncomputable def planeLinearCLM
    (R : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    (ℝ × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 2) :=
  (ContinuousLinearMap.fst ℝ ℝ _).prod
    (R.toLinearIsometry.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ _))

private lemma planeLinearCLM_mink (R : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (v : ℝ × EuclideanSpace ℝ (Fin 2)) :
    TauCeti.minkowskiNormSq (planeLinearCLM R v) = TauCeti.minkowskiNormSq v := by
  simp [planeLinearCLM, TauCeti.minkowskiNormSq_def]

private lemma planeLinearCLM_cone (R : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    MapsTo (planeLinearCLM R) (TauCeti.futureCone _) (TauCeti.futureCone _) :=
  fun _ hv ↦ by simpa [planeLinearCLM, TauCeti.mem_futureCone] using hv

private noncomputable def planeLinearIso
    (R : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    PaperLib.Geometry.Hyperbolic.HyperboloidSpace (EuclideanSpace ℝ (Fin 2)) ≃ᵢ
      PaperLib.Geometry.Hyperbolic.HyperboloidSpace (EuclideanSpace ℝ (Fin 2)) where
  toFun := PaperLib.Geometry.Hyperbolic.HyperboloidSpace.lorentzIsometry (planeLinearCLM_mink R)
    (planeLinearCLM_cone R)
  invFun := PaperLib.Geometry.Hyperbolic.HyperboloidSpace.lorentzIsometry
    (planeLinearCLM_mink R.symm) (planeLinearCLM_cone R.symm)
  left_inv _ := PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext <| by
    rw [PaperLib.Geometry.Hyperbolic.HyperboloidSpace.val_lorentzIsometry,
      PaperLib.Geometry.Hyperbolic.HyperboloidSpace.val_lorentzIsometry]; simp [planeLinearCLM]
  right_inv _ := PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext <| by
    rw [PaperLib.Geometry.Hyperbolic.HyperboloidSpace.val_lorentzIsometry,
      PaperLib.Geometry.Hyperbolic.HyperboloidSpace.val_lorentzIsometry]; simp [planeLinearCLM]
  isometry_toFun := PaperLib.Geometry.Hyperbolic.HyperboloidSpace.isometry_lorentzIsometry _ _

private lemma val_planeLinearIso (R : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (p : PaperLib.Geometry.Hyperbolic.HyperboloidSpace (EuclideanSpace ℝ (Fin 2))) :
    ((planeLinearIso R p).toHyperboloid : ℝ × EuclideanSpace ℝ (Fin 2)) =
      ((p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin 2)).1,
        R (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin 2)).2) :=
  PaperLib.Geometry.Hyperbolic.HyperboloidSpace.val_lorentzIsometry _ _ p

private lemma measurePreserving_of_spatial_conj
    (Ψ : PaperLib.Geometry.Hyperbolic.HyperboloidSpace (EuclideanSpace ℝ (Fin 2)) ≃ᵢ
      PaperLib.Geometry.Hyperbolic.HyperboloidSpace (EuclideanSpace ℝ (Fin 2)))
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (hF_meas : Measurable F)
    (hinter : ∀ x, hyperboloidPlaneSpatialEquiv (Ψ (hyperboloidPlaneSpatialEquiv.symm x)) = F x)
    (hF_map : (volume.withDensity fun x : EuclideanSpace ℝ (Fin 2) ↦
      ENNReal.ofReal (1 / Real.sqrt (1 + ‖x‖ ^ 2))).map F =
      volume.withDensity fun x : EuclideanSpace ℝ (Fin 2) ↦
        ENNReal.ofReal (1 / Real.sqrt (1 + ‖x‖ ^ 2))) :
    MeasurePreserving Ψ hyperbolicAreaMeasure hyperbolicAreaMeasure := by
  refine ⟨Ψ.continuous.measurable, ?_⟩
  have hcomp : (Ψ : PaperLib.Geometry.Hyperbolic.HyperboloidSpace _ → _) ∘
    hyperboloidPlaneSpatialEquiv.symm =
      hyperboloidPlaneSpatialEquiv.symm ∘ F := funext fun x ↦
    hyperboloidPlaneSpatialEquiv.injective <| by
      rw [Function.comp_apply, Function.comp_apply, MeasurableEquiv.apply_symm_apply, hinter x]
  change hyperbolicAreaMeasure.map Ψ = hyperbolicAreaMeasure
  rw [hyperbolicAreaMeasure_def,
    Measure.map_map Ψ.continuous.measurable hyperboloidPlaneSpatialEquiv.symm.measurable, hcomp,
    ← Measure.map_map hyperboloidPlaneSpatialEquiv.symm.measurable hF_meas, hF_map]

private lemma measurePreserving_planeLinearIso
    (R : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    MeasurePreserving (planeLinearIso R) hyperbolicAreaMeasure hyperbolicAreaMeasure := by
  refine measurePreserving_of_spatial_conj (planeLinearIso R) R R.continuous.measurable
    (fun x ↦ by
      rw [hyperboloidPlaneSpatialEquiv_apply, val_planeLinearIso]
      exact congrArg R (congrArg Prod.snd (val_hyperboloidPlaneSpatialEquiv_symm x))) ?_
  ext s hs
  rw [Measure.map_apply R.continuous.measurable hs, withDensity_apply _ hs,
    withDensity_apply _ (R.continuous.measurable hs), ← lintegral_indicator hs,
    ← lintegral_indicator (R.continuous.measurable hs)]
  symm
  rw [← R.measurePreserving.lintegral_comp_emb R.toHomeomorph.measurableEmbedding]
  refine lintegral_congr fun x ↦ ?_
  change s.indicator (fun a ↦ ENNReal.ofReal (1 / Real.sqrt (1 + ‖a‖ ^ 2))) (R x) =
    (R ⁻¹' s).indicator (fun a ↦ ENNReal.ofReal (1 / Real.sqrt (1 + ‖a‖ ^ 2))) x
  by_cases hx : R x ∈ s
  · have hx' : x ∈ R ⁻¹' s := hx
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx', R.norm_map]
  · have hx' : x ∉ R ⁻¹' s := hx
    rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']

private lemma lintegral_oneDim_boost_eq (α y : ℝ) (g : ℝ → ℝ≥0∞) :
    (∫⁻ x : ℝ, ENNReal.ofReal (1 / Real.sqrt (1 + (x ^ 2 + y ^ 2))) *
      g (Real.sinh α * Real.sqrt (1 + (x ^ 2 + y ^ 2)) + Real.cosh α * x) ∂volume) =
    ∫⁻ x : ℝ, ENNReal.ofReal (1 / Real.sqrt (1 + (x ^ 2 + y ^ 2))) * g x ∂volume := by
  set c := Real.sqrt (1 + y ^ 2)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hc_sq : c ^ 2 = 1 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hrad_id : ∀ u : ℝ,
      Real.sqrt (1 + ((c * Real.sinh u) ^ 2 + y ^ 2)) = c * Real.cosh u := fun u ↦ by
    rw [show 1 + ((c * Real.sinh u) ^ 2 + y ^ 2) = (c * Real.cosh u) ^ 2 by
      linear_combination -hc_sq - c ^ 2 * Real.cosh_sq_sub_sinh_sq u,
      Real.sqrt_sq (mul_nonneg hc_pos.le (Real.cosh_pos u).le)]
  have hsub : ∀ φ : ℝ → ℝ≥0∞,
      (∫⁻ x : ℝ, ENNReal.ofReal (1 / Real.sqrt (1 + (x ^ 2 + y ^ 2))) * φ x ∂volume) =
        ∫⁻ u : ℝ, φ (c * Real.sinh u) ∂volume := fun φ ↦ by
    let f : ℝ → ℝ := fun u ↦ c * Real.sinh u
    have hf_range : f '' univ = univ := by
      rw [image_univ]; ext x; simp only [mem_range, mem_univ, iff_true]
      exact ⟨Real.arsinh (x / c), by dsimp [f]; rw [Real.sinh_arsinh, mul_div_cancel₀ _ hc_pos.ne']⟩
    let w : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (1 / Real.sqrt (1 + (x ^ 2 + y ^ 2))) * φ x
    have hchg := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn MeasurableSet.univ
      (fun u _ ↦ ((Real.hasDerivAt_sinh u).const_mul c).hasDerivWithinAt)
      (fun _ _ _ _ hu ↦ mul_le_mul_of_nonneg_left (Real.sinh_le_sinh.mpr hu) hc_pos.le) w
    rw [hf_range, setLIntegral_univ, setLIntegral_univ] at hchg
    rw [show (∫⁻ x : ℝ, w x ∂volume) = _ from hchg]
    refine lintegral_congr fun u ↦ ?_
    have hpos_cu : 0 < c * Real.cosh u := mul_pos hc_pos (Real.cosh_pos u)
    dsimp [w, f]; rw [hrad_id u, ← mul_assoc, ← ENNReal.ofReal_mul hpos_cu.le,
      mul_one_div_cancel hpos_cu.ne', ENNReal.ofReal_one, one_mul]
  rw [hsub _, hsub g, show (fun u : ℝ ↦ g (Real.sinh α * Real.sqrt (1 + ((c * Real.sinh u) ^ 2 +
    y ^ 2)) + Real.cosh α * (c * Real.sinh u))) = fun u ↦ g (c * Real.sinh (u + α)) by
      ext u; congr 1; rw [hrad_id u, Real.sinh_add]; ring]
  exact lintegral_add_right_eq_self (fun u ↦ g (c * Real.sinh u)) α

private lemma measurePreserving_planeBoostIso (α : ℝ) :
    MeasurePreserving (planeBoostIso α) hyperbolicAreaMeasure hyperbolicAreaMeasure := by
  let B : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    hyperboloidPlaneSpatialEquiv ∘ planeBoostIso α ∘ hyperboloidPlaneSpatialEquiv.symm
  have hB_meas : Measurable B :=
    hyperboloidPlaneSpatialEquiv.measurable.comp
      ((planeBoostIso α).continuous.measurable.comp hyperboloidPlaneSpatialEquiv.symm.measurable)
  refine measurePreserving_of_spatial_conj (planeBoostIso α) B hB_meas (fun _ ↦ rfl) ?_
  have hB_coord : ∀ q : ℝ × ℝ,
      euclideanFinTwoProdEquiv (B (euclideanFinTwoProdEquiv.symm q)) =
        (Real.sinh α * Real.sqrt (1 + (q.1 ^ 2 + q.2 ^ 2)) + Real.cosh α * q.1, q.2) := fun q ↦ by
    set p₀ := hyperboloidPlaneSpatialEquiv.symm (euclideanFinTwoProdEquiv.symm q)
    have hB_eq : B (euclideanFinTwoProdEquiv.symm q) =
        (planeBoostAlongFirstCLM α (p₀.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin 2))).2 := by
      dsimp only [B, Function.comp_apply]
      rw [hyperboloidPlaneSpatialEquiv_apply, val_planeBoostIso]
    have hp₀_val : (p₀.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin 2)) =
        (Real.sqrt (1 + (q.1 ^ 2 + q.2 ^ 2)), euclideanFinTwoProdEquiv.symm q) := by
      dsimp only [p₀]
      rw [val_hyperboloidPlaneSpatialEquiv_symm, norm_sq_euclideanFinTwoProdEquiv_symm]
    obtain ⟨_, hx0, hx1⟩ := planeBoostAlongFirstCLM_apply α
      (Real.sqrt (1 + (q.1 ^ 2 + q.2 ^ 2)), euclideanFinTwoProdEquiv.symm q)
    rw [hB_eq, hp₀_val]; ext
    · simpa [euclideanFinTwoProdEquiv, MeasurableEquiv.finTwoArrow] using hx0
    · simpa [euclideanFinTwoProdEquiv, MeasurableEquiv.finTwoArrow] using hx1
  ext s hs
  rw [Measure.map_apply hB_meas hs, withDensity_apply _ hs, withDensity_apply _ (hB_meas hs),
    ← lintegral_indicator hs, ← lintegral_indicator (hB_meas hs)]
  let g₂ : ℝ × ℝ → ℝ≥0∞ := (euclideanFinTwoProdEquiv.symm ⁻¹' s).indicator 1
  have hg₂_meas : Measurable g₂ :=
    measurable_const.indicator (euclideanFinTwoProdEquiv.symm.measurable hs)
  let F₁ : ℝ × ℝ → ℝ≥0∞ := fun q ↦ ENNReal.ofReal (1 / Real.sqrt (1 + (q.1 ^ 2 + q.2 ^ 2))) *
    g₂ (Real.sinh α * Real.sqrt (1 + (q.1 ^ 2 + q.2 ^ 2)) + Real.cosh α * q.1, q.2)
  let F₂ : ℝ × ℝ → ℝ≥0∞ := fun q ↦ ENNReal.ofReal (1 / Real.sqrt (1 + (q.1 ^ 2 + q.2 ^ 2))) * g₂ q
  have hlhs : (∫⁻ x, (B ⁻¹' s).indicator
      (fun x ↦ ENNReal.ofReal (1 / Real.sqrt (1 + ‖x‖ ^ 2))) x ∂volume) =
      ∫⁻ q : ℝ × ℝ, F₁ q ∂volume := by
    rw [← measurePreserving_euclideanFinTwoProdEquiv.symm.lintegral_comp_emb
      euclideanFinTwoProdEquiv.symm.measurableEmbedding]
    refine lintegral_congr fun q ↦ ?_
    have hmem : euclideanFinTwoProdEquiv.symm q ∈ B ⁻¹' s ↔
        (Real.sinh α * Real.sqrt (1 + (q.1 ^ 2 + q.2 ^ 2)) + Real.cosh α * q.1, q.2) ∈
          euclideanFinTwoProdEquiv.symm ⁻¹' s := by
      rw [mem_preimage, mem_preimage, ← hB_coord q, MeasurableEquiv.symm_apply_apply]
    by_cases hq : euclideanFinTwoProdEquiv.symm q ∈ B ⁻¹' s
    · simp [F₁, hq, g₂, Set.indicator_of_mem (hmem.mp hq), norm_sq_euclideanFinTwoProdEquiv_symm]
    · simp [F₁, hq, g₂, Set.indicator_of_notMem (mt hmem.mpr hq)]
  have hrhs : (∫⁻ x, s.indicator
      (fun x ↦ ENNReal.ofReal (1 / Real.sqrt (1 + ‖x‖ ^ 2))) x ∂volume) =
      ∫⁻ q : ℝ × ℝ, F₂ q ∂volume := by
    rw [← measurePreserving_euclideanFinTwoProdEquiv.symm.lintegral_comp_emb
      euclideanFinTwoProdEquiv.symm.measurableEmbedding]
    refine lintegral_congr fun q ↦ ?_
    by_cases hq : euclideanFinTwoProdEquiv.symm q ∈ s <;>
      simp [F₂, hq, g₂, norm_sq_euclideanFinTwoProdEquiv_symm]
  have hm0 : Measurable fun q : ℝ × ℝ ↦ ENNReal.ofReal (1 / Real.sqrt (1 + (q.1 ^ 2 + q.2 ^ 2))) :=
    by fun_prop
  rw [hlhs, hrhs]
  change ∫⁻ q : ℝ × ℝ, F₁ q ∂(volume.prod volume) = ∫⁻ q : ℝ × ℝ, F₂ q ∂(volume.prod volume)
  rw [lintegral_prod_symm F₁ (hm0.mul (hg₂_meas.comp (by fun_prop))).aemeasurable,
    lintegral_prod_symm F₂ (hm0.mul hg₂_meas).aemeasurable]
  exact lintegral_congr fun y ↦ lintegral_oneDim_boost_eq α y (fun x ↦ g₂ (x, y))

private def planeRotVec (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a * x 0 - b * x 1, b * x 0 + a * x 1]

private noncomputable def planeRotationCS (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := by
  let mkLin : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := fun a b ↦
    { toFun := planeRotVec a b
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [planeRotVec] <;> ring
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp [planeRotVec] <;> ring }
  have hcomp : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → ∀ x, planeRotVec a b (planeRotVec a (-b) x) = x :=
    fun a b hab x ↦ by
      ext i; fin_cases i
      · change planeRotVec a b (planeRotVec a (-b) x) 0 = x 0
        simp only [planeRotVec, WithLp.equiv_symm_apply, PiLp.toLp_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]; linear_combination x 0 * hab
      · change planeRotVec a b (planeRotVec a (-b) x) 1 = x 1
        simp only [planeRotVec, WithLp.equiv_symm_apply, PiLp.toLp_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]; linear_combination x 1 * hab
  have hcs' : c ^ 2 + (-s) ^ 2 = 1 := by linear_combination hcs
  refine
    { toLinearEquiv := LinearEquiv.ofLinearMap (mkLin c s) (mkLin c (-s))
        (LinearMap.ext (hcomp c s hcs)) (LinearMap.ext fun x ↦ by
          change planeRotVec c (-s) (planeRotVec c s x) = x
          simpa only [neg_neg] using hcomp c (-s) hcs' x)
      norm_map' := fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        change ‖planeRotVec c s x‖ ^ 2 = ‖x‖ ^ 2
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [planeRotVec, WithLp.equiv_symm_apply, PiLp.toLp_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
        linear_combination (x 0 ^ 2 + x 1 ^ 2) * hcs }

private lemma exists_measurePreserving_isometry_origin_to
    (p : PaperLib.Geometry.Hyperbolic.HyperboloidSpace (EuclideanSpace ℝ (Fin 2))) :
    ∃ Φ : PaperLib.Geometry.Hyperbolic.HyperboloidSpace (EuclideanSpace ℝ (Fin 2)) ≃ᵢ
        PaperLib.Geometry.Hyperbolic.HyperboloidSpace (EuclideanSpace ℝ (Fin 2)),
      MeasurePreserving Φ hyperbolicAreaMeasure hyperbolicAreaMeasure ∧
      Φ PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin = p := by
  set x : EuclideanSpace ℝ (Fin 2) := (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin 2)).2
  by_cases hx : x = 0
  · refine ⟨IsometryEquiv.refl _, MeasurePreserving.id hyperbolicAreaMeasure, ?_⟩
    apply PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext
    have ht_sq : (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin 2)).1 ^ 2 = 1 := by
      have h := p.time_sq; rw [show ‖x‖ = 0 by simp [hx]] at h; linarith
    have ht_eq : (1 : ℝ) = (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin 2)).1 := by
      nlinarith [p.time_pos]
    rw [show IsometryEquiv.refl _ PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin =
        (PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin :
          PaperLib.Geometry.Hyperbolic.HyperboloidSpace (EuclideanSpace ℝ (Fin 2))) from rfl,
      PaperLib.Geometry.Hyperbolic.HyperboloidSpace.val_origin]
    exact Prod.ext ht_eq hx.symm
  · have hr_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    set c := x 0 / ‖x‖; set s := x 1 / ‖x‖
    have hcs : c ^ 2 + s ^ 2 = 1 := by
      dsimp [c, s]
      have hnorm : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      field_simp [hr_pos.ne']; linarith
    let R := planeRotationCS c s hcs; set α := Real.arsinh ‖x‖
    let Φ := (planeBoostIso α).trans (planeLinearIso R)
    refine ⟨Φ, (measurePreserving_planeLinearIso R).comp (measurePreserving_planeBoostIso α), ?_⟩
    apply PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext
    let o : PaperLib.Geometry.Hyperbolic.HyperboloidSpace (EuclideanSpace ℝ (Fin 2)) :=
      PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin
    have ho_val : (o.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin 2)) = (1, 0) :=
      PaperLib.Geometry.Hyperbolic.HyperboloidSpace.val_origin
    have hboost_val : ((planeBoostIso α o).toHyperboloid : ℝ × EuclideanSpace ℝ (Fin 2)) =
        (Real.cosh α, (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.sinh α, 0]) := by
      obtain ⟨ht, hx0, hx1⟩ := planeBoostAlongFirstCLM_apply α (1, 0)
      rw [val_planeBoostIso, ho_val]
      refine Prod.ext (by simpa using ht) ?_
      ext i; fin_cases i
      · simpa using hx0
      · simpa using hx1
    have hΦ_val : ((Φ o).toHyperboloid : ℝ × EuclideanSpace ℝ (Fin 2)) =
        (Real.cosh α, planeRotVec c s ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.sinh α, 0])) := by
      rw [show Φ o = planeLinearIso R (planeBoostIso α o) from rfl, val_planeLinearIso, hboost_val]
      rfl
    rw [hΦ_val]
    have hsh : Real.sinh α = ‖x‖ := Real.sinh_arsinh ‖x‖
    refine Prod.ext (by rw [Real.cosh_arsinh, ← p.time_sq, Real.sqrt_sq p.time_pos.le]) ?_
    ext i; fin_cases i
    · change planeRotVec c s ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.sinh α, 0]) 0 = x 0
      simp only [planeRotVec, WithLp.equiv_symm_apply, PiLp.toLp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, sub_zero, hsh]
      exact div_mul_cancel₀ _ hr_pos.ne'
    · change planeRotVec c s ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.sinh α, 0]) 1 = x 1
      simp only [planeRotVec, WithLp.equiv_symm_apply, PiLp.toLp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero, hsh]
      exact div_mul_cancel₀ _ hr_pos.ne'

/-- **Exact area of closed geodesic balls in the hyperbolic plane.** For every center
`p : PaperLib.Geometry.Hyperbolic.HyperboloidSpace (EuclideanSpace ℝ (Fin 2))` and every radius `0
  ≤ ρ`,
`hyperbolicAreaMeasure (closedBall p ρ) =
ENNReal.ofReal (2 * π * spaceFormBallVolFactor (-1) 2 ρ)`. -/
theorem hyperbolicAreaMeasure_closedBall
    (p : PaperLib.Geometry.Hyperbolic.HyperboloidSpace (EuclideanSpace ℝ (Fin 2))) {ρ : ℝ} (hρ : 0
      ≤ ρ) :
    hyperbolicAreaMeasure (Metric.closedBall p ρ) =
      ENNReal.ofReal (2 * Real.pi * spaceFormBallVolFactor (-1) 2 ρ) := by
  obtain ⟨Φ, hΦ_meas, hΦ_orig⟩ := exists_measurePreserving_isometry_origin_to p
  rw [← hΦ_meas.measure_preimage measurableSet_closedBall.nullMeasurableSet,
    show Φ ⁻¹' Metric.closedBall p ρ = Metric.closedBall
      PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin ρ by
      ext q; simp only [mem_preimage, Metric.mem_closedBall, ← hΦ_orig, Φ.dist_eq],
    hyperbolicAreaMeasure_closedBall_origin hρ]

/-- **Two-sided constant-curvature `-1` space-form ball volume bounds** for
`MeasureTheory.hyperbolicAreaMeasure` on `PaperLib.Geometry.Hyperbolic.HyperboloidSpace
  (EuclideanSpace ℝ (Fin 2))`,
matching the `hlo` and `hhi` hypotheses of `coveringNumber_ratio_of_spaceForm`,
`coveringNumber_inter_closedBall_le_poly`, and hyperbolic majorizing-measure transfers with
`c = 2 * Real.pi`, `k₁ = k₂ = 1`, and `n = 2`. -/
theorem hyperbolicAreaMeasure_closedBall_le_and_ge
    (p : PaperLib.Geometry.Hyperbolic.HyperboloidSpace (EuclideanSpace ℝ (Fin 2))) {ρ : ℝ} (hρ : 0
      ≤ ρ) :
    ENNReal.ofReal ((2 * Real.pi) * spaceFormBallVolFactor (-1) 2 ρ) ≤
        hyperbolicAreaMeasure (Metric.closedBall p ρ) ∧
      hyperbolicAreaMeasure (Metric.closedBall p ρ) ≤
        ENNReal.ofReal ((2 * Real.pi) * spaceFormBallVolFactor (-1) 2 ρ) := by
  rw [hyperbolicAreaMeasure_closedBall p hρ]; exact ⟨le_rfl, le_rfl⟩

end HyperbolicPlaneArea

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Concrete Euclidean plane witness.** On `EuclideanSpace ℝ (Fin 2)` with Lebesgue volume,
the closed disk `closedBall 0 2` satisfies both the Euclidean volumetric lower bound and the
convex `3 ^ 2`-factor upper bound at scale `ε = 1`. -/
theorem euclidean_plane_convex_covering_witness :
    let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 2
    ENNReal.ofReal 4 ≤ (Metric.coveringNumber (1 : ℝ≥0) B : ℝ≥0∞) ∧
      (Metric.coveringNumber (1 : ℝ≥0) B : ℝ≥0∞) ≤ ENNReal.ofReal 36 := by
  intro B
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp [finrank_euclideanSpace]
  have hvolB : volume B = ENNReal.ofReal 4 *
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    have h := addHaar_closedBall_scaling (volume : Measure (EuclideanSpace ℝ (Fin 2))) 0
      (by norm_num : (0 : ℝ) ≤ 2)
    rw [hdim, show ((2 : ℝ) ^ 2) = 4 by norm_num] at h; exact h
  have hratio : volume B / volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) =
      ENNReal.ofReal 4 := by
    rw [hvolB, ENNReal.mul_div_cancel_right (addHaar_closedBall_zero_one_pos volume).ne'
      (addHaar_closedBall_zero_one_ne_top volume)]
  refine ⟨?_, ?_⟩
  · have hlo := normedSpace_volumetric_covering_lower (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      B (ε := 1) zero_lt_one
    rw [hdim, hratio] at hlo; simpa using hlo
  · have hhi := normedSpace_convex_covering_three_div (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (A := B) (ε := 1) (convex_closedBall 0 2)
      ⟨0, Metric.closedBall_subset_closedBall (by norm_num)⟩ zero_lt_one
    rw [hdim, hratio] at hhi
    exact hhi.trans_eq <| by
      rw [show (3 / ((1 : ℝ≥0) : ℝ)) ^ 2 = 9 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num

/-- **Hyperbolic-plane volumetric growth witness.** For curvature `κ = -1` and dimension `n = 2`,
the ratio `(1 / 12) ^ 2 * (spaceFormBallVolFactor (-1) 2 12 / spaceFormBallVolFactor (-1) 2 1)`
strictly exceeds `1`, witnessing exponential hyperbolic ball-volume growth and showing why the
Euclidean `(1 / ε) ^ d` scaling law fails in negative curvature at large scales. -/
theorem hyperbolic_plane_volumetric_growth_witness :
    (1 : ℝ) < (1 / (12 : ℝ)) ^ 2 *
      (spaceFormBallVolFactor (-1) 2 12 / spaceFormBallVolFactor (-1) 2 1) := by
  have h12 : spaceFormBallVolFactor (-1) 2 12 = Real.cosh 12 - 1 := by
    have h := spaceFormBallVolFactor_neg_two (k := 1) zero_lt_one 12; norm_num at h; exact h
  have h1 : spaceFormBallVolFactor (-1) 2 1 = Real.cosh 1 - 1 := by
    have h := spaceFormBallVolFactor_neg_two (k := 1) zero_lt_one 1; norm_num at h; exact h
  rw [h12, h1]
  have hcosh1_pos : 0 < Real.cosh 1 - 1 := by
    rw [Real.cosh_eq]
    have : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [Real.exp_one_gt_two, Real.exp_pos (-1)]
  have hcosh1_lt : Real.cosh 1 - 1 < 1 := by
    rw [Real.cosh_eq]
    have : Real.exp (-1) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
    linarith [Real.exp_one_lt_three]
  have hcosh12_gt : (2000 : ℝ) < Real.cosh 12 - 1 := by
    rw [Real.cosh_eq]
    have hpow : (2 : ℝ) ^ 12 < (Real.exp 1) ^ 12 :=
      pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by norm_num)
    rw [← Real.exp_natCast_mul] at hpow; norm_num at hpow
    linarith [Real.exp_pos (-12)]
  have hdiv : (2000 : ℝ) < (Real.cosh 12 - 1) / (Real.cosh 1 - 1) := by
    rw [lt_div_iff₀ hcosh1_pos]; nlinarith
  nlinarith

/-- **Concrete hyperbolic-plane witness** instantiating `coveringNumber_inter_closedBall_le_poly`
unconditionally via `MeasureTheory.hyperbolicAreaMeasure` on
`PaperLib.Geometry.Hyperbolic.HyperboloidSpace (EuclideanSpace ℝ (Fin 2))`. -/
theorem hyperbolicAreaMeasure_local_poly_covering_witness
    (p₀ : PaperLib.Geometry.Hyperbolic.HyperboloidSpace (EuclideanSpace ℝ (Fin 2))) :
    (Metric.coveringNumber (Real.toNNReal (1 / 2))
        ((Set.univ : Set (PaperLib.Geometry.Hyperbolic.HyperboloidSpace (EuclideanSpace ℝ (Fin
          2)))) ∩
          Metric.closedBall p₀ 1) : ℝ≥0∞) ≤
      ENNReal.ofReal (sinhDivId 2 * 36) := by
  have h1sq : -(1 : ℝ) ^ 2 = -1 := by norm_num
  refine (coveringNumber_inter_closedBall_le_poly
    (μ := hyperbolicAreaMeasure) (c := 2 * Real.pi) (k₁ := 1) (k₂ := 1) (R := 1) (n := 2)
    (by positivity) zero_le_one le_rfl (by norm_num)
    (fun x ρ hρ _ ↦ by rw [h1sq]; exact (hyperbolicAreaMeasure_closedBall_le_and_ge x hρ.le).1)
    (fun x ρ hρ _ ↦ by rw [h1sq]; exact (hyperbolicAreaMeasure_closedBall_le_and_ge x hρ.le).2)
    Set.univ p₀ (r := 1) (ε := 1 / 2) zero_lt_one le_rfl (by norm_num) (by norm_num)).trans_eq ?_
  congr 1; norm_num; ring

end Witnesses

end MeasureTheory
