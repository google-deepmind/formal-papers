/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import PaperLib.Geometry.Integral.DirectionalProjection
public import PaperLib.Probability.StochasticGeometry.PoissonLineProcess.Basic
public import PaperLib.Probability.StochasticGeometry.PoissonLineProcess.Cox
public import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
public import PaperLib.Probability.StochasticGeometry.VoronoiTessellation
public import Mathlib.Geometry.Euclidean.PerpBisector

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Planar Poisson Line Processes, Secant Intersections, and Perpendicular Bisector Pushforwards

Normal-form planar lines on `EuclideanSpace ℝ (Fin 2)` (factored onto the canonical normal-offset
carrier `PaperLib.Geometry.planarLineCarrier` in
`PaperLib.Probability.StochasticGeometry.PoissonLineProcess.Basic`), directional and isotropic
Crofton intensity measures on `[0, π) × ℝ` and `[0, 2π) × ℝ` (factored onto
`PaperLib.Probability.StochasticGeometry.PoissonLineProcess.Cox` and bridged to
`PaperLib.ProbabilityTheory.plpIntensityMeasure` and
`PaperLib.ProbabilityTheory.IsPoissonLineProcess`), exact Crofton segment-hitting formulas and
marked one-dimensional secant intersection pushforwards, and polar/radial intensity pushforwards
for perpendicular bisectors around a fixed site `x₀ ∈ ℝ²`.

## Main declarations

- `ProbabilityTheory.planarNormalVec`, `ProbabilityTheory.planarLineDirVec`,
  `ProbabilityTheory.planarNormalLine`, `ProbabilityTheory.planarNormalLine_eq_planarLineCarrier`,
  `ProbabilityTheory.normalLineHitSet`, `ProbabilityTheory.forgetLineOrientation`: normal-form
  planar lines factored onto `PaperLib.Geometry.planarLineCarrier`, hitting loci in `[0, π) × ℝ`,
  and the `2`-to-`1` orientation quotient `PaperLib.Geometry.planarLineFold` from `[0, 2π) × ℝ`.
- `ProbabilityTheory.croftonIntensity`, `ProbabilityTheory.isotropicCroftonIntensity`,
  `ProbabilityTheory.directedCroftonIntensity`, `ProbabilityTheory.directedIsotropicIntensity`,
  `ProbabilityTheory.translateLineParam`,
  `ProbabilityTheory.map_swapAngle_comp_fold_plpIntensityMeasure`,
  `ProbabilityTheory.isPoissonRandomMeasure_isotropicCroftonIntensity_of_isPoissonLineProcess`,
  `ProbabilityTheory.isPoissonLineProcess_of_isotropicCroftonIntensity`: directional and isotropic
  Crofton intensity measures, Euclidean translation shear on line parameters, and exact
  measure-preserving equivalences with `PaperLib.ProbabilityTheory.plpIntensityMeasure` and
  `PaperLib.ProbabilityTheory.IsPoissonLineProcess`.
- `ProbabilityTheory.isPoissonRandomMeasure_croftonIntensity_poissonLaw`,
  `ProbabilityTheory.isPoissonRandomMeasure_map_forgetLineOrientation`,
  `ProbabilityTheory.isPoissonRandomMeasure_map_translateLineParam`: canonical realization,
  orientation-forgetting pushforward, and translation invariance of planar Poisson line processes.
- `ProbabilityTheory.croftonIntensity_normalLineHitSet_segment`,
  `ProbabilityTheory.isotropicCroftonIntensity_normalLineHitSet_segment`,
  `ProbabilityTheory.croftonIntensity_normalLineHitSet_horizontal_segment`,
  `ProbabilityTheory.volume_setOf_planarNormalLine_inter_tilted_segment_of_mem_Ioo`,
  `ProbabilityTheory.secantCoord`, `ProbabilityTheory.secantMarkMap`,
  `ProbabilityTheory.isPoissonRandomMeasure_map_secantMarkMap`: Crofton segment-hitting formulas and
  marked secant intersection Poisson pushforward.
- `ProbabilityTheory.bisectorDist`, `ProbabilityTheory.bisectorPolarCoord`,
  `ProbabilityTheory.bisectorPolarIntensity`, `ProbabilityTheory.bisectorRadialIntensity`,
  `ProbabilityTheory.map_bisectorPolarCoord_restrict_compl_singleton`,
  `ProbabilityTheory.map_bisectorDist_restrict_compl_singleton`,
  `ProbabilityTheory.isPoissonRandomMeasure_map_bisectorPolarCoord`,
  `ProbabilityTheory.not_exists_isotropic_rate_eq_bisector_expected_count_real`:
  inhomogeneous bisector intensity pushforwards and quadratic-vs-linear separation against
  isotropic Crofton lines.

## References

* Alexei Kanel-Belov, Mehdi Golafshan, Sergey Malev, Roman Yavich, *On the Distribution function
  of area and perimeter for planar poisson line process*, arXiv:2205.05151 (2022) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace ProbabilityTheory

private lemma integral_measureReal_eq_of_lt_top {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N Λ) {S : Set X}
    (hS : MeasurableSet S) (hfin : Λ S < ∞) :
    ∫ ω, (N ω).real S ∂P = Λ.real S := by
  have hint : Integrable (S.indicator (1 : X → ℝ)) Λ :=
    (integrable_indicator_iff hS).mpr (integrableOn_const hfin.ne)
  have hpt (μ : Measure X) : μ.real S = ∫ x, S.indicator (1 : X → ℝ) x ∂μ :=
    (integral_indicator_one hS).symm
  simp_rw [hpt]
  rw [hN.integral_integral_eq (measurable_one.indicator hS) hint, integral_indicator_one hS]

/-! ### Planar Normal-Form Lines, Orientation Quotient, and Crofton Intensities -/

/-- The unit normal vector `n(φ) = (sin φ, cos φ) = polarUnitVec (π / 2 - φ)` in
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def planarNormalVec (φ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  polarUnitVec (Real.pi / 2 - φ)

lemma planarNormalVec_def (φ : ℝ) : planarNormalVec φ = !₂[Real.sin φ, Real.cos φ] := by
  ext i
  fin_cases i <;> simp [planarNormalVec, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]

@[simp, grind =] lemma planarNormalVec_apply_zero (φ : ℝ) :
    planarNormalVec φ 0 = Real.sin φ := by
  simp [planarNormalVec, Real.cos_pi_div_two_sub]

@[simp, grind =] lemma planarNormalVec_apply_one (φ : ℝ) :
    planarNormalVec φ 1 = Real.cos φ := by
  simp [planarNormalVec, Real.sin_pi_div_two_sub]

/-- `planarNormalVec φ` equals `polarUnitVec (π / 2 - φ)`. -/
theorem planarNormalVec_eq_polarUnitVec (φ : ℝ) :
    planarNormalVec φ = polarUnitVec (Real.pi / 2 - φ) := rfl

/-- Every `planarNormalVec φ` has Euclidean norm `1`. -/
@[simp, grind =] theorem norm_planarNormalVec (φ : ℝ) : ‖planarNormalVec φ‖ = 1 :=
  norm_polarUnitVec (Real.pi / 2 - φ)

/-- `planarNormalVec` is continuous on `ℝ`. -/
@[continuity, fun_prop] theorem continuous_planarNormalVec : Continuous planarNormalVec :=
  continuous_polarUnitVec.comp (continuous_const.sub continuous_id)

/-- Inner product of `z ∈ ℝ²` with `planarNormalVec φ` on the right. -/
theorem inner_planarNormalVec_right (φ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    ⟪z, planarNormalVec φ⟫ = z 0 * Real.sin φ + z 1 * Real.cos φ := by
  rw [planarNormalVec_eq_polarUnitVec, real_inner_comm, ← polarCoordProjUnit_def,
    polarCoordProjUnit_eq, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]

/-- Inner product of `planarNormalVec φ` with `z ∈ ℝ²` on the left. -/
theorem inner_planarNormalVec_left (φ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    ⟪planarNormalVec φ, z⟫ = z 0 * Real.sin φ + z 1 * Real.cos φ := by
  rw [real_inner_comm, inner_planarNormalVec_right]

/-- The orthogonal unit direction vector `u(φ) = (cos φ, -sin φ) = polarUnitVec (-φ)` along
`planarNormalLine φ p`. -/
@[expose] def planarLineDirVec (φ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  polarUnitVec (-φ)

lemma planarLineDirVec_def (φ : ℝ) : planarLineDirVec φ = !₂[Real.cos φ, -Real.sin φ] := by
  ext i
  fin_cases i <;> simp [planarLineDirVec]

@[simp, grind =] lemma planarLineDirVec_apply_zero (φ : ℝ) :
    planarLineDirVec φ 0 = Real.cos φ := by
  simp [planarLineDirVec]

@[simp, grind =] lemma planarLineDirVec_apply_one (φ : ℝ) :
    planarLineDirVec φ 1 = -Real.sin φ := by
  simp [planarLineDirVec]

/-- `planarLineDirVec φ` equals `polarUnitVec (-φ)`. -/
theorem planarLineDirVec_eq_polarUnitVec (φ : ℝ) : planarLineDirVec φ = polarUnitVec (-φ) := rfl

/-- `planarLineDirVec φ` equals `-polarOrthVec (π / 2 - φ)`. -/
theorem planarLineDirVec_eq_neg_polarOrthVec (φ : ℝ) :
    planarLineDirVec φ = -polarOrthVec (Real.pi / 2 - φ) := by
  ext i
  fin_cases i <;> simp [planarLineDirVec, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]

/-- Every `planarLineDirVec φ` has Euclidean norm `1`. -/
@[simp, grind =] theorem norm_planarLineDirVec (φ : ℝ) : ‖planarLineDirVec φ‖ = 1 :=
  norm_polarUnitVec (-φ)

/-- `planarLineDirVec φ` is orthogonal to `planarNormalVec φ`. -/
@[simp, grind =] theorem inner_planarLineDirVec_planarNormalVec (φ : ℝ) :
    ⟪planarLineDirVec φ, planarNormalVec φ⟫ = 0 := by
  rw [planarLineDirVec_eq_neg_polarOrthVec, planarNormalVec_eq_polarUnitVec, inner_neg_left,
    inner_polarOrthVec_polarUnitVec, neg_zero]

/-- Inner product of `z ∈ ℝ²` with `planarLineDirVec φ` on the right. -/
theorem inner_planarLineDirVec_right (φ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    ⟪z, planarLineDirVec φ⟫ = z 0 * Real.cos φ - z 1 * Real.sin φ := by
  rw [planarLineDirVec_eq_polarUnitVec, real_inner_comm, ← polarCoordProjUnit_def,
    polarCoordProjUnit_eq, Real.cos_neg, Real.sin_neg]
  ring

/-- The planar normal-form line `ℓ(φ, p) = {(x, y) ∈ ℝ² : x sin φ + y cos φ = p}`, factored onto
`PaperLib.Geometry.planarLineCarrier (π / 2 - φ) p`. -/
@[expose] def planarNormalLine (φ p : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  PaperLib.Geometry.planarLineCarrier (Real.pi / 2 - φ) p

/-- Identification of `planarNormalLine φ p` with
`PaperLib.Geometry.planarLineCarrier (π / 2 - φ) p`. -/
theorem planarNormalLine_eq_planarLineCarrier (φ p : ℝ) :
    planarNormalLine φ p = PaperLib.Geometry.planarLineCarrier (Real.pi / 2 - φ) p := rfl

lemma planarNormalLine_def (φ p : ℝ) :
    planarNormalLine φ p = {z | z 0 * Real.sin φ + z 1 * Real.cos φ = p} := by
  ext z
  simp [planarNormalLine, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]

@[simp, grind =] lemma mem_planarNormalLine_iff {φ p : ℝ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ planarNormalLine φ p ↔ z 0 * Real.sin φ + z 1 * Real.cos φ = p := by
  simp [planarNormalLine, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]

/-- Inner-product characterization of `planarNormalLine φ p`. -/
theorem mem_planarNormalLine_iff_inner {φ p : ℝ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ planarNormalLine φ p ↔ ⟪z, planarNormalVec φ⟫ = p := by
  rw [planarNormalLine_eq_planarLineCarrier, PaperLib.Geometry.planarLineCarrier_def,
    Set.mem_ofPred_eq, real_inner_comm, planarNormalVec_eq_polarUnitVec]

/-- The orthogonal basepoint `p • planarNormalVec φ` lies on `planarNormalLine φ p`. -/
theorem smul_planarNormalVec_mem_planarNormalLine (φ p : ℝ) :
    p • planarNormalVec φ ∈ planarNormalLine φ p :=
  PaperLib.Geometry.smul_polarUnitVec_mem_planarLineCarrier (Real.pi / 2 - φ) p

/-- Every normal-form line `planarNormalLine φ p` is nonempty. -/
theorem planarNormalLine_nonempty (φ p : ℝ) : (planarNormalLine φ p).Nonempty :=
  PaperLib.Geometry.planarLineCarrier_nonempty (Real.pi / 2 - φ) p

/-- Parametric representation `ℓ(φ, p) = {p n(φ) + s u(φ) : s ∈ ℝ}` of `planarNormalLine φ p`. -/
theorem planarNormalLine_eq_range (φ p : ℝ) :
    planarNormalLine φ p =
      Set.range (fun s : ℝ ↦ p • planarNormalVec φ + s • planarLineDirVec φ) := by
  rw [planarNormalLine_eq_planarLineCarrier, PaperLib.Geometry.planarLineCarrier_eq_range]
  ext z
  simp only [Set.mem_range, PaperLib.Geometry.planarLineParam_def,
    planarNormalVec_eq_polarUnitVec, planarLineDirVec_eq_neg_polarOrthVec, smul_neg]
  exact ⟨fun ⟨v, hv⟩ ↦ ⟨-v, by simpa only [neg_smul, neg_neg] using hv⟩,
    fun ⟨s, hs⟩ ↦ ⟨-s, by simpa only [neg_smul, sub_eq_add_neg] using hs⟩⟩

/-- Every normal-form line `planarNormalLine φ p` is closed in `ℝ²`. -/
theorem isClosed_planarNormalLine (φ p : ℝ) : IsClosed (planarNormalLine φ p) :=
  PaperLib.Geometry.isClosed_planarLineCarrier (Real.pi / 2 - φ) p

/-- Every normal-form line `planarNormalLine φ p` is convex in `ℝ²`. -/
theorem convex_planarNormalLine (φ p : ℝ) : Convex ℝ (planarNormalLine φ p) :=
  PaperLib.Geometry.convex_planarLineCarrier (Real.pi / 2 - φ) p

/-- Every point on `planarNormalLine φ p` has norm at least `|p|`. -/
theorem abs_le_norm_of_mem_planarNormalLine {φ p : ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ planarNormalLine φ p) : |p| ≤ ‖z‖ :=
  PaperLib.Geometry.abs_le_norm_of_mem_planarLineCarrier hz

/-- The Euclidean distance from the origin `0` to `planarNormalLine φ p` equals `|p|`. -/
@[simp, grind =] theorem infDist_zero_planarNormalLine (φ p : ℝ) :
    Metric.infDist (0 : EuclideanSpace ℝ (Fin 2)) (planarNormalLine φ p) = |p| :=
  PaperLib.Geometry.infDist_zero_planarLineCarrier (Real.pi / 2 - φ) p

/-- `planarNormalLine φ p` meets `Metric.closedBall 0 r` if and only if `|p| ≤ r`. -/
theorem planarNormalLine_inter_closedBall_zero_nonempty_iff (φ p r : ℝ) :
    (planarNormalLine φ p ∩ Metric.closedBall 0 r).Nonempty ↔ |p| ≤ r :=
  PaperLib.Geometry.planarLineCarrier_inter_closedBall_zero_nonempty_iff (Real.pi / 2 - φ) p r

/-- `planarNormalLine φ p` meets `Metric.ball 0 r` if and only if `|p| < r`. -/
theorem planarNormalLine_inter_ball_zero_nonempty_iff (φ p r : ℝ) :
    (planarNormalLine φ p ∩ Metric.ball 0 r).Nonempty ↔ |p| < r :=
  PaperLib.Geometry.planarLineCarrier_inter_ball_zero_nonempty_iff (Real.pi / 2 - φ) p r

/-- Orientation symmetry: `planarNormalLine (φ + π) (-p) = planarNormalLine φ p`. -/
theorem planarNormalLine_add_pi_neg (φ p : ℝ) :
    planarNormalLine (φ + Real.pi) (-p) = planarNormalLine φ p := by
  rw [planarNormalLine_eq_planarLineCarrier, planarNormalLine_eq_planarLineCarrier,
    show Real.pi / 2 - (φ + Real.pi) = Real.pi / 2 - φ - Real.pi by ring,
    PaperLib.Geometry.planarLineCarrier_sub_pi]

/-- Orientation symmetry: `planarNormalLine (φ - π) (-p) = planarNormalLine φ p`. -/
theorem planarNormalLine_sub_pi_neg (φ p : ℝ) :
    planarNormalLine (φ - Real.pi) (-p) = planarNormalLine φ p := by
  rw [planarNormalLine_eq_planarLineCarrier, planarNormalLine_eq_planarLineCarrier,
    show Real.pi / 2 - (φ - Real.pi) = Real.pi / 2 - φ + Real.pi by ring,
    PaperLib.Geometry.planarLineCarrier_add_pi]

/-- Applying `planarLineSwapAngle ∘ planarLineFold` maps cylinder line parameters `(θ, r)` to
normal-form strip parameters representing the same geometric line `planarLineCarrier θ r`. -/
theorem planarNormalLine_swapAngle_comp_fold (q : ℝ × ℝ) :
    planarNormalLine
        (PaperLib.Geometry.planarLineSwapAngle (PaperLib.Geometry.planarLineFold q)).1
        (PaperLib.Geometry.planarLineSwapAngle (PaperLib.Geometry.planarLineFold q)).2 =
      PaperLib.Geometry.planarLineCarrier q.1 q.2 := by
  rw [planarNormalLine_eq_planarLineCarrier,
    PaperLib.Geometry.planarLineCarrier_pi_div_two_sub_planarLineSwapAngle,
    PaperLib.Geometry.planarLineCarrier_planarLineFold]

/-- Applying `planarLineUnfold ∘ planarLineSwapAngle` maps normal-form strip parameters `(φ, p)` to
cylinder line parameters representing the same geometric line `planarNormalLine φ p`. -/
theorem planarLineCarrier_unfold_comp_swapAngle (q : ℝ × ℝ) :
    PaperLib.Geometry.planarLineCarrier
        (PaperLib.Geometry.planarLineUnfold (PaperLib.Geometry.planarLineSwapAngle q)).1
        (PaperLib.Geometry.planarLineUnfold (PaperLib.Geometry.planarLineSwapAngle q)).2 =
      planarNormalLine q.1 q.2 := by
  rw [PaperLib.Geometry.planarLineCarrier_planarLineUnfold,
    PaperLib.Geometry.planarLineCarrier_planarLineSwapAngle,
    planarNormalLine_eq_planarLineCarrier]

/-- The canonical normal-line hitting locus `{(φ, p) ∈ [0, π) × ℝ : ℓ(φ, p) ∩ E ≠ ∅}`. -/
@[expose] def normalLineHitSet (E : Set (EuclideanSpace ℝ (Fin 2))) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | q.1 ∈ Set.Ico 0 Real.pi ∧ (planarNormalLine q.1 q.2 ∩ E).Nonempty}

lemma normalLineHitSet_def (E : Set (EuclideanSpace ℝ (Fin 2))) :
    normalLineHitSet E =
      {q : ℝ × ℝ | q.1 ∈ Set.Ico 0 Real.pi ∧ (planarNormalLine q.1 q.2 ∩ E).Nonempty} := by rfl

@[simp, grind =] lemma mem_normalLineHitSet_iff {E : Set (EuclideanSpace ℝ (Fin 2))}
    {q : ℝ × ℝ} :
    q ∈ normalLineHitSet E ↔
      q.1 ∈ Set.Ico 0 Real.pi ∧ (planarNormalLine q.1 q.2 ∩ E).Nonempty := by rfl

@[simp, grind =] lemma normalLineHitSet_empty :
    normalLineHitSet (∅ : Set (EuclideanSpace ℝ (Fin 2))) = ∅ := by ext; simp

/-- Monotonicity of `normalLineHitSet` under set inclusion. -/
theorem normalLineHitSet_mono {E₁ E₂ : Set (EuclideanSpace ℝ (Fin 2))} (h : E₁ ⊆ E₂) :
    normalLineHitSet E₁ ⊆ normalLineHitSet E₂ :=
  fun _ ⟨hφ, z, hz₁, hz₂⟩ ↦ ⟨hφ, z, hz₁, h hz₂⟩

/-- The normal-line hitting locus of `Metric.closedBall 0 r` is `[0, π) × [-r, r]`. -/
theorem normalLineHitSet_closedBall_zero (r : ℝ) :
    normalLineHitSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) =
      Set.Ico 0 Real.pi ×ˢ Set.Icc (-r) r := by
  ext ⟨φ, p⟩; simp only [mem_normalLineHitSet_iff,
    planarNormalLine_inter_closedBall_zero_nonempty_iff, mem_prod, mem_Icc, abs_le]

/-- The `2`-to-`1` orientation-forgetting map `Υ(θ, p) = (θ, p)` on `θ < π` and `(θ - π, -p)` on
`θ ≥ π`, factored onto `PaperLib.Geometry.planarLineFold`. -/
@[expose] def forgetLineOrientation (q : ℝ × ℝ) : ℝ × ℝ :=
  PaperLib.Geometry.planarLineFold q

lemma forgetLineOrientation_def (q : ℝ × ℝ) :
    forgetLineOrientation q = if q.1 < Real.pi then q else (q.1 - Real.pi, -q.2) := by rfl

/-- Evaluation of `forgetLineOrientation` when `q.1 < π`. -/
theorem forgetLineOrientation_of_lt_pi {q : ℝ × ℝ} (hq : q.1 < Real.pi) :
    forgetLineOrientation q = q :=
  PaperLib.Geometry.planarLineFold_of_lt_pi hq

/-- Evaluation of `forgetLineOrientation` when `π ≤ q.1`. -/
theorem forgetLineOrientation_of_pi_le {q : ℝ × ℝ} (hq : Real.pi ≤ q.1) :
    forgetLineOrientation q = (q.1 - Real.pi, -q.2) :=
  PaperLib.Geometry.planarLineFold_of_pi_le hq

@[simp, grind =] lemma forgetLineOrientation_zero_left (p : ℝ) :
    forgetLineOrientation (0, p) = (0, p) := forgetLineOrientation_of_lt_pi Real.pi_pos

@[simp, grind =] lemma forgetLineOrientation_pi_left (p : ℝ) :
    forgetLineOrientation (Real.pi, p) = (0, -p) := by
  rw [forgetLineOrientation_of_pi_le le_rfl, sub_self]

/-- `forgetLineOrientation` is Borel measurable on `ℝ × ℝ`. -/
@[fun_prop] theorem measurable_forgetLineOrientation : Measurable forgetLineOrientation :=
  PaperLib.Geometry.measurable_planarLineFold

/-- `forgetLineOrientation` preserves `planarNormalLine` everywhere on `ℝ × ℝ`. -/
@[simp, grind =] theorem planarNormalLine_forgetLineOrientation (q : ℝ × ℝ) :
    planarNormalLine (forgetLineOrientation q).1 (forgetLineOrientation q).2 =
      planarNormalLine q.1 q.2 := by
  by_cases hq : q.1 < Real.pi
  · rw [forgetLineOrientation_of_lt_pi hq]
  · rw [forgetLineOrientation_of_pi_le (not_lt.mp hq), planarNormalLine_sub_pi_neg]

/-- `forgetLineOrientation` maps `[0, 2π) × ℝ` into `[0, π) × ℝ`. -/
theorem mapsTo_forgetLineOrientation :
    Set.MapsTo forgetLineOrientation (Set.Ico 0 (2 * Real.pi) ×ˢ (Set.univ : Set ℝ))
      (Set.Ico 0 Real.pi ×ˢ (Set.univ : Set ℝ)) :=
  PaperLib.Geometry.mapsTo_planarLineFold

/-- Exact `2`-to-`1` fiber of `forgetLineOrientation` inside `[0, 2π) × ℝ` over `[0, π) × ℝ`. -/
theorem preimage_forgetLineOrientation_inter_directed {φ : ℝ} (hφ : φ ∈ Set.Ico 0 Real.pi)
    (p : ℝ) :
    forgetLineOrientation ⁻¹' {(φ, p)} ∩ (Set.Ico 0 (2 * Real.pi) ×ˢ (Set.univ : Set ℝ)) =
      {(φ, p), (φ + Real.pi, -p)} ∧ (φ, p) ≠ (φ + Real.pi, -p) :=
  PaperLib.Geometry.preimage_planarLineFold_inter_directed hφ p

/-- The directional Crofton intensity measure `Λ_F(dφ dp) = (1_{[0, π)}(φ) F(φ) dφ) ⊗ dp`,
factored onto `PaperLib.ProbabilityTheory.croftonIntensity`. -/
@[expose] def croftonIntensity (F : ℝ → ℝ≥0∞) : Measure (ℝ × ℝ) :=
  PaperLib.ProbabilityTheory.croftonIntensity F

lemma croftonIntensity_def (F : ℝ → ℝ≥0∞) :
    croftonIntensity F = ((volume.restrict (Set.Ico 0 Real.pi)).withDensity F).prod volume := by rfl

@[simp, grind =] lemma croftonIntensity_zero : croftonIntensity 0 = 0 :=
  PaperLib.ProbabilityTheory.croftonIntensity_zero

@[simp, grind =] lemma croftonIntensity_prod (F : ℝ → ℝ≥0∞) (A B : Set ℝ) :
    croftonIntensity F (A ×ˢ B) =
      ((volume.restrict (Set.Ico 0 Real.pi)).withDensity F) A * volume B :=
  PaperLib.ProbabilityTheory.croftonIntensity_prod F A B

/-- Joint Lebesgue density representation `Λ_F = (1_{[0, π)}(φ) F(φ)) · vol_{ℝ × ℝ}`. -/
theorem croftonIntensity_eq_withDensity {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    croftonIntensity F =
      (volume : Measure (ℝ × ℝ)).withDensity (fun q ↦ (Set.Ico 0 Real.pi).indicator F q.1) :=
  PaperLib.ProbabilityTheory.croftonIntensity_eq_withDensity hF

/-- Excising the null boundary `{0} × ℝ` leaves `croftonIntensity F` unchanged. -/
theorem restrict_Ioo_prod_univ_croftonIntensity (F : ℝ → ℝ≥0∞) :
    (croftonIntensity F).restrict (Set.Ioo 0 Real.pi ×ˢ Set.univ) = croftonIntensity F :=
  PaperLib.ProbabilityTheory.restrict_Ioo_prod_univ_croftonIntensity F

/-- Evaluating `croftonIntensity F` on `normalLineHitSet E` equals its value on
`{q | (planarNormalLine q.1 q.2 ∩ E).Nonempty}`. -/
theorem croftonIntensity_normalLineHitSet_eq (F : ℝ → ℝ≥0∞)
    {E : Set (EuclideanSpace ℝ (Fin 2))} :
    croftonIntensity F (normalLineHitSet E) =
      croftonIntensity F {q : ℝ × ℝ | (planarNormalLine q.1 q.2 ∩ E).Nonempty} := by
  refine le_antisymm (measure_mono fun _ hq ↦ hq.2) ?_
  have hsupp : croftonIntensity F ((Set.Ico 0 Real.pi)ᶜ ×ˢ Set.univ) = 0 := by
    rw [croftonIntensity_prod, withDensity_apply _ measurableSet_Ico.compl,
      Measure.restrict_restrict measurableSet_Ico.compl, Set.compl_inter_self,
      Measure.restrict_empty, lintegral_zero_measure, zero_mul]
  have hcov : {q : ℝ × ℝ | (planarNormalLine q.1 q.2 ∩ E).Nonempty} ⊆
      normalLineHitSet E ∪ ((Set.Ico 0 Real.pi)ᶜ ×ˢ Set.univ) := fun ⟨φ, _⟩ hhit ↦
    if hφ : φ ∈ Set.Ico 0 Real.pi then Or.inl ⟨hφ, hhit⟩ else Or.inr ⟨hφ, trivial⟩
  exact (measure_mono hcov).trans ((measure_union_le _ _).trans_eq (by rw [hsupp, add_zero]))

/-- The isotropic Crofton intensity measure `Λ_λ = λ · (Leb|_{[0, π)} ⊗ Leb)`, factored onto
`PaperLib.ProbabilityTheory.isotropicCroftonIntensity`. -/
@[expose] def isotropicCroftonIntensity (rate : ℝ≥0∞) : Measure (ℝ × ℝ) :=
  PaperLib.ProbabilityTheory.isotropicCroftonIntensity rate

lemma isotropicCroftonIntensity_def (rate : ℝ≥0∞) :
    isotropicCroftonIntensity rate = croftonIntensity (fun _ ↦ rate) := by rfl

@[simp, grind =] lemma isotropicCroftonIntensity_zero : isotropicCroftonIntensity 0 = 0 :=
  PaperLib.ProbabilityTheory.isotropicCroftonIntensity_zero

/-- Scalar-multiple representation of `isotropicCroftonIntensity`. -/
theorem isotropicCroftonIntensity_eq_smul (rate : ℝ≥0∞) :
    isotropicCroftonIntensity rate =
      rate • ((volume.restrict (Set.Ico 0 Real.pi)).prod volume) :=
  PaperLib.ProbabilityTheory.isotropicCroftonIntensity_eq_smul rate

/-- The directed Crofton intensity measure `Λ̃_G(dθ dp) = (1_{[0, 2π)}(θ) G(θ) dθ) ⊗ dp`,
factored onto `PaperLib.ProbabilityTheory.directedCroftonIntensity`. -/
@[expose] def directedCroftonIntensity (G : ℝ → ℝ≥0∞) : Measure (ℝ × ℝ) :=
  PaperLib.ProbabilityTheory.directedCroftonIntensity G

lemma directedCroftonIntensity_def (G : ℝ → ℝ≥0∞) :
    directedCroftonIntensity G =
      ((volume.restrict (Set.Ico 0 (2 * Real.pi))).withDensity G).prod volume := by rfl

@[simp, grind =] lemma directedCroftonIntensity_zero : directedCroftonIntensity 0 = 0 :=
  PaperLib.ProbabilityTheory.directedCroftonIntensity_zero

/-- The directed isotropic Crofton intensity measure `Λ̃_λ` on `[0, 2π) × ℝ`, factored onto
`PaperLib.ProbabilityTheory.directedIsotropicIntensity`. -/
@[expose] def directedIsotropicIntensity (rate : ℝ≥0∞) : Measure (ℝ × ℝ) :=
  PaperLib.ProbabilityTheory.directedIsotropicIntensity rate

lemma directedIsotropicIntensity_def (rate : ℝ≥0∞) :
    directedIsotropicIntensity rate = directedCroftonIntensity (fun _ ↦ rate) := by rfl

@[simp, grind =] lemma directedIsotropicIntensity_zero : directedIsotropicIntensity 0 = 0 :=
  PaperLib.ProbabilityTheory.directedIsotropicIntensity_zero

/-- Whenever `F` is almost everywhere finite on `[0, π)`, `croftonIntensity F` is `σ`-finite. -/
theorem sigmaFinite_croftonIntensity {F : ℝ → ℝ≥0∞}
    (hF : ∀ᵐ φ ∂volume.restrict (Set.Ico 0 Real.pi), F φ ≠ ∞) :
    SigmaFinite (croftonIntensity F) :=
  PaperLib.ProbabilityTheory.sigmaFinite_croftonIntensity hF

/-- For any finite rate `rate ≠ ∞`, `isotropicCroftonIntensity rate` is `σ`-finite. -/
theorem sigmaFinite_isotropicCroftonIntensity {rate : ℝ≥0∞} (hrate : rate ≠ ∞) :
    SigmaFinite (isotropicCroftonIntensity rate) :=
  PaperLib.ProbabilityTheory.sigmaFinite_isotropicCroftonIntensity hrate

/-- `σ`-finiteness instance for `isotropicCroftonIntensity (r : ℝ≥0∞)` (`r : ℝ≥0`). -/
instance instSigmaFiniteIsotropicCroftonIntensityCoe (r : ℝ≥0) :
    SigmaFinite (isotropicCroftonIntensity (r : ℝ≥0∞)) :=
  PaperLib.ProbabilityTheory.instSigmaFiniteIsotropicCroftonIntensityCoe r

/-- `σ`-finiteness instance for `isotropicCroftonIntensity (ENNReal.ofReal lam)`. -/
instance instSigmaFiniteIsotropicCroftonIntensityOfReal (lam : ℝ) :
    SigmaFinite (isotropicCroftonIntensity (ENNReal.ofReal lam)) :=
  PaperLib.ProbabilityTheory.instSigmaFiniteIsotropicCroftonIntensityOfReal lam

/-- **Canonical realization of a planar Poisson line process.** -/
theorem isPoissonRandomMeasure_croftonIntensity_poissonLaw (F : ℝ → ℝ≥0∞)
    [SigmaFinite (croftonIntensity F)] :
    TauCeti.Probability.IsPoissonRandomMeasure
      (croftonIntensity F).poissonLaw id (croftonIntensity F) :=
  TauCeti.Probability.isPoissonRandomMeasure_poissonLaw (croftonIntensity F)

/-- Every planar Poisson line process with `σ`-finite intensity `croftonIntensity F` has Giry law
`(croftonIntensity F).poissonLaw`. -/
theorem map_eq_croftonIntensity_poissonLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (ℝ × ℝ)} (F : ℝ → ℝ≥0∞) [SigmaFinite (croftonIntensity F)]
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (croftonIntensity F)) :
    P.map N = (croftonIntensity F).poissonLaw := hN.map_eq_poissonLaw

/-- Pushing `directedCroftonIntensity G` forward along `forgetLineOrientation` sums the opposite
direction intensities `G φ + G (φ + π)` on `[0, π) × ℝ`. -/
theorem map_forgetLineOrientation_directedCroftonIntensity {G : ℝ → ℝ≥0∞} (hG : Measurable G) :
    (directedCroftonIntensity G).map forgetLineOrientation =
      croftonIntensity (fun φ ↦ G φ + G (φ + Real.pi)) :=
  PaperLib.ProbabilityTheory.map_planarLineFold_directedCroftonIntensity hG

/-- **Orientation-forgetting isotropic pushforward.** -/
theorem map_forgetLineOrientation_directedIsotropicIntensity_div_two (rate : ℝ≥0∞) :
    (directedIsotropicIntensity (rate / 2)).map forgetLineOrientation =
      isotropicCroftonIntensity rate :=
  PaperLib.ProbabilityTheory.map_planarLineFold_directedIsotropicIntensity_div_two rate

/-- Pushing a directed Poisson line process of intensity `directedIsotropicIntensity (rate / 2)`
forward along `forgetLineOrientation` yields an isotropic Poisson line process of rate `rate`. -/
theorem isPoissonRandomMeasure_map_forgetLineOrientation {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Measure (ℝ × ℝ)} (rate : ℝ≥0∞)
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M (directedIsotropicIntensity (rate / 2))) :
    TauCeti.Probability.IsPoissonRandomMeasure P
      (fun ω ↦ (M ω).map forgetLineOrientation) (isotropicCroftonIntensity rate) := by
  simpa only [map_forgetLineOrientation_directedIsotropicIntensity_div_two] using
    hM.map measurable_forgetLineOrientation

/-- Pushing `PaperLib.ProbabilityTheory.plpIntensityMeasure lamL` on `[0, 2π) × (0, ∞)` forward
along `planarLineSwapAngle ∘ planarLineFold` yields `isotropicCroftonIntensity (ENNReal.ofReal
lamL)` on `[0, π) × ℝ`, matching `planarLineCarrier` to `planarNormalLine`. -/
theorem map_swapAngle_comp_fold_plpIntensityMeasure (lamL : ℝ) :
    (PaperLib.ProbabilityTheory.plpIntensityMeasure lamL).map
        (PaperLib.Geometry.planarLineSwapAngle ∘ PaperLib.Geometry.planarLineFold) =
      isotropicCroftonIntensity (ENNReal.ofReal lamL) :=
  PaperLib.ProbabilityTheory.map_planarLineSwapAngle_comp_fold_plpIntensityMeasure lamL

/-- Pushing `isotropicCroftonIntensity (ENNReal.ofReal lamL)` on `[0, π) × ℝ` forward along
`planarLineUnfold ∘ planarLineSwapAngle` yields `PaperLib.ProbabilityTheory.plpIntensityMeasure
lamL` on `[0, 2π) × (0, ∞)`, matching `planarNormalLine` to `planarLineCarrier`. -/
theorem map_unfold_comp_swapAngle_isotropicCroftonIntensity (lamL : ℝ) :
    (isotropicCroftonIntensity (ENNReal.ofReal lamL)).map
        (PaperLib.Geometry.planarLineUnfold ∘ PaperLib.Geometry.planarLineSwapAngle) =
      PaperLib.ProbabilityTheory.plpIntensityMeasure lamL :=
  PaperLib.ProbabilityTheory.map_planarLineUnfold_comp_swapAngle_isotropicCroftonIntensity lamL

/-- Pushing a homogeneous `PaperLib.ProbabilityTheory.IsPoissonLineProcess` on
`[0, 2π) × (0, ∞)` forward along `planarLineSwapAngle ∘ planarLineFold` produces an isotropic
Crofton Poisson line process on `[0, π) × ℝ`. -/
theorem isPoissonRandomMeasure_isotropicCroftonIntensity_of_isPoissonLineProcess
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Φ_L : Ω → Measure (ℝ × ℝ)} {lamL : ℝ}
    (h : PaperLib.ProbabilityTheory.IsPoissonLineProcess P Φ_L lamL) :
    TauCeti.Probability.IsPoissonRandomMeasure P
      (fun ω ↦ (Φ_L ω).map
        (PaperLib.Geometry.planarLineSwapAngle ∘ PaperLib.Geometry.planarLineFold))
      (isotropicCroftonIntensity (ENNReal.ofReal lamL)) :=
  h.map_planarLineSwapAngle_comp_fold

/-- Pushing an isotropic Crofton Poisson line process on `[0, π) × ℝ` forward along
`planarLineUnfold ∘ planarLineSwapAngle` produces a homogeneous
`PaperLib.ProbabilityTheory.IsPoissonLineProcess` on `[0, 2π) × (0, ∞)`. -/
theorem isPoissonLineProcess_of_isotropicCroftonIntensity
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure (ℝ × ℝ)} {lamL : ℝ}
    (h : TauCeti.Probability.IsPoissonRandomMeasure P N
      (isotropicCroftonIntensity (ENNReal.ofReal lamL))) :
    PaperLib.ProbabilityTheory.IsPoissonLineProcess P
      (fun ω ↦ (N ω).map
        (PaperLib.Geometry.planarLineUnfold ∘ PaperLib.Geometry.planarLineSwapAngle)) lamL :=
  PaperLib.ProbabilityTheory.isPoissonLineProcess_map_planarLineUnfold_comp_swapAngle h

/-- Parameter-space shear `τ_v(φ, p) = (φ, p + v₀ sin φ + v₁ cos φ)` induced by `v ∈ ℝ²`. -/
@[expose] def translateLineParam (v : EuclideanSpace ℝ (Fin 2)) (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1, q.2 + (v 0 * Real.sin q.1 + v 1 * Real.cos q.1))

lemma translateLineParam_def (v : EuclideanSpace ℝ (Fin 2)) (q : ℝ × ℝ) :
    translateLineParam v q = (q.1, q.2 + (v 0 * Real.sin q.1 + v 1 * Real.cos q.1)) := by rfl

@[simp, grind =] lemma translateLineParam_fst (v : EuclideanSpace ℝ (Fin 2)) (q : ℝ × ℝ) :
    (translateLineParam v q).1 = q.1 := by rfl

@[simp, grind =] lemma translateLineParam_snd (v : EuclideanSpace ℝ (Fin 2)) (q : ℝ × ℝ) :
    (translateLineParam v q).2 = q.2 + (v 0 * Real.sin q.1 + v 1 * Real.cos q.1) := by rfl

@[simp, grind =] lemma translateLineParam_zero (q : ℝ × ℝ) : translateLineParam 0 q = q := by
  ext <;> simp

/-- `translateLineParam v` is Borel measurable on `ℝ × ℝ`. -/
@[fun_prop] theorem measurable_translateLineParam (v : EuclideanSpace ℝ (Fin 2)) :
    Measurable (translateLineParam v) := by unfold translateLineParam; fun_prop

/-- Translating `planarNormalLine φ p` by `v ∈ ℝ²` shifts its offset by `v₀ sin φ + v₁ cos φ`. -/
theorem vadd_planarNormalLine (v : EuclideanSpace ℝ (Fin 2)) (φ p : ℝ) :
    v +ᵥ planarNormalLine φ p =
      planarNormalLine φ (p + (v 0 * Real.sin φ + v 1 * Real.cos φ)) := by
  rw [planarNormalLine_eq_planarLineCarrier, planarNormalLine_eq_planarLineCarrier,
    PaperLib.Geometry.vadd_planarLineCarrier, ← planarNormalVec_eq_polarUnitVec,
    inner_planarNormalVec_left]

/-- **Translation invariance of directional Crofton intensity.** -/
theorem map_translateLineParam_croftonIntensity (v : EuclideanSpace ℝ (Fin 2)) (F : ℝ → ℝ≥0∞) :
    (croftonIntensity F).map (translateLineParam v) = croftonIntensity F := by
  ext s hs
  rw [Measure.map_apply (measurable_translateLineParam v) hs, croftonIntensity_def,
    Measure.prod_apply (measurable_translateLineParam v hs), Measure.prod_apply hs]
  exact lintegral_congr fun φ ↦
    measure_preimage_add_right volume (v 0 * Real.sin φ + v 1 * Real.cos φ) (Prod.mk φ ⁻¹' s)

/-- Pushing any planar Poisson line process of intensity `croftonIntensity F` forward along
`translateLineParam v` preserves its intensity `croftonIntensity F`. -/
theorem isPoissonRandomMeasure_map_translateLineParam {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (ℝ × ℝ)} (v : EuclideanSpace ℝ (Fin 2)) (F : ℝ → ℝ≥0∞)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (croftonIntensity F)) :
    TauCeti.Probability.IsPoissonRandomMeasure P
      (fun ω ↦ (N ω).map (translateLineParam v)) (croftonIntensity F) := by
  simpa only [map_translateLineParam_croftonIntensity] using
    hN.map (measurable_translateLineParam v)

/-! ### Crofton Segment-Hitting Calculus and Marked Secant Intersections -/

/-- `planarNormalLine φ p` meets `segment ℝ A B` iff `p ∈ Set.uIcc ⟪A, n(φ)⟫ ⟪B, n(φ)⟫`. -/
theorem planarNormalLine_inter_segment_nonempty_iff (φ p : ℝ) (A B : EuclideanSpace ℝ (Fin 2)) :
    (planarNormalLine φ p ∩ segment ℝ A B).Nonempty ↔
      p ∈ Set.uIcc (A 0 * Real.sin φ + A 1 * Real.cos φ)
        (B 0 * Real.sin φ + B 1 * Real.cos φ) := by
  rw [planarNormalLine_eq_planarLineCarrier,
    PaperLib.Geometry.planarLineCarrier_inter_segment_nonempty_iff,
    ← planarNormalVec_eq_polarUnitVec, inner_planarNormalVec_left, inner_planarNormalVec_left]

/-- At angle `φ ∈ ℝ`, the Lebesgue measure of offsets `p` hitting `segment ℝ A B` equals
`|(B₀ - A₀) sin φ + (B₁ - A₁) cos φ|`. -/
theorem volume_setOf_planarNormalLine_inter_segment_nonempty (φ : ℝ)
    (A B : EuclideanSpace ℝ (Fin 2)) :
    volume {p : ℝ | (planarNormalLine φ p ∩ segment ℝ A B).Nonempty} =
      ENNReal.ofReal |(B 0 - A 0) * Real.sin φ + (B 1 - A 1) * Real.cos φ| := by
  rw [show {p : ℝ | (planarNormalLine φ p ∩ segment ℝ A B).Nonempty} =
      {p : ℝ | (PaperLib.Geometry.planarLineCarrier (Real.pi / 2 - φ) p ∩ segment ℝ A B).Nonempty}
      from rfl,
    PaperLib.Geometry.volume_setOf_planarLineCarrier_inter_segment_nonempty,
    ← planarNormalVec_eq_polarUnitVec, inner_planarNormalVec_left]
  rfl

/-- For any `A, B ∈ ℝ²`, `normalLineHitSet (segment ℝ A B)` is Borel measurable in `ℝ × ℝ`. -/
theorem measurableSet_normalLineHitSet_segment (A B : EuclideanSpace ℝ (Fin 2)) :
    MeasurableSet (normalLineHitSet (segment ℝ A B)) := by
  have hclosed : IsClosed {q : ℝ × ℝ | (planarNormalLine q.1 q.2 ∩ segment ℝ A B).Nonempty} := by
    rw [show {q : ℝ × ℝ | (planarNormalLine q.1 q.2 ∩ segment ℝ A B).Nonempty} =
      {q : ℝ × ℝ | min (A 0 * Real.sin q.1 + A 1 * Real.cos q.1)
          (B 0 * Real.sin q.1 + B 1 * Real.cos q.1) ≤ q.2 ∧
        q.2 ≤ max (A 0 * Real.sin q.1 + A 1 * Real.cos q.1)
          (B 0 * Real.sin q.1 + B 1 * Real.cos q.1)} from
      Set.ext fun ⟨φ, p⟩ ↦ planarNormalLine_inter_segment_nonempty_iff φ p A B]
    exact (isClosed_le (by fun_prop) continuous_snd).inter
      (isClosed_le continuous_snd (by fun_prop))
  exact (measurableSet_Ico.preimage measurable_fst).inter hclosed.measurableSet

/-- **Exact directional Crofton segment-hitting measure.** -/
theorem croftonIntensity_normalLineHitSet_segment {F : ℝ → ℝ≥0∞} (hF : Measurable F)
    (A B : EuclideanSpace ℝ (Fin 2)) :
    croftonIntensity F (normalLineHitSet (segment ℝ A B)) =
      ∫⁻ φ in Set.Ico 0 Real.pi,
        F φ * ENNReal.ofReal |(B 0 - A 0) * Real.sin φ + (B 1 - A 1) * Real.cos φ| ∂volume := by
  rw [croftonIntensity_def, Measure.prod_apply (measurableSet_normalLineHitSet_segment A B)]
  have hm_w : Measurable (fun φ : ℝ ↦
      ENNReal.ofReal |(B 0 - A 0) * Real.sin φ + (B 1 - A 1) * Real.cos φ|) := by fun_prop
  have hslice : ∀ᵐ φ ∂(volume.restrict (Set.Ico 0 Real.pi)).withDensity F,
      volume (Prod.mk φ ⁻¹' normalLineHitSet (segment ℝ A B)) =
        ENNReal.ofReal |(B 0 - A 0) * Real.sin φ + (B 1 - A 1) * Real.cos φ| :=
    ((ae_restrict_mem measurableSet_Ico).filter_mono
      (withDensity_absolutelyContinuous _ F).ae_le).mono fun φ hφ ↦ by
      rw [show Prod.mk φ ⁻¹' normalLineHitSet (segment ℝ A B) =
          {p : ℝ | (planarNormalLine φ p ∩ segment ℝ A B).Nonempty} by ext p; simp [hφ],
        volume_setOf_planarNormalLine_inter_segment_nonempty]
  rw [lintegral_congr_ae hslice,
    lintegral_withDensity_eq_lintegral_mul₀ hF.aemeasurable hm_w.aemeasurable]
  simp only [Pi.mul_apply]

private lemma lintegral_abs_inner_planarNormalVec_Ico (v : EuclideanSpace ℝ (Fin 2)) :
    (∫⁻ φ in Set.Ico 0 Real.pi,
      ENNReal.ofReal |v 0 * Real.sin φ + v 1 * Real.cos φ| ∂volume) =
      ENNReal.ofReal (2 * ‖v‖) := by
  rcases eq_or_ne v 0 with rfl | hv; · simp
  have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let z : ℂ := complexEuclideanEquiv.symm v
  have hz_norm : ‖z‖ = ‖v‖ := complexEuclideanEquiv.symm.norm_map v
  set γ : ℝ := Complex.arg z
  have hv_polar : v 0 = ‖v‖ * Real.cos γ ∧ v 1 = ‖v‖ * Real.sin γ := by
    have h := Complex.norm_mul_exp_arg_mul_I z
    have hre := congrArg Complex.re h; have him := congrArg Complex.im h
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero,
      hz_norm] at hre him
    exact ⟨by linarith [show z.re = v 0 by simp [z]], by linarith [show z.im = v 1 by simp [z]]⟩
  have hid (φ : ℝ) : |v 0 * Real.sin φ + v 1 * Real.cos φ| = ‖v‖ * |Real.sin (φ + γ)| := by
    rw [hv_polar.1, hv_polar.2, show ‖v‖ * Real.cos γ * Real.sin φ +
        ‖v‖ * Real.sin γ * Real.cos φ = ‖v‖ * Real.sin (φ + γ) by rw [Real.sin_add]; ring,
      abs_mul, abs_of_pos hnorm_pos]
  have hper : Function.Periodic (fun φ : ℝ ↦ |Real.sin φ|) Real.pi := fun φ ↦ by
    dsimp; rw [Real.sin_add_pi, abs_neg]
  have hint_sin : ∫ φ in (0 : ℝ)..Real.pi, |Real.sin (φ + γ)| = 2 := by
    have h1 := hper.intervalIntegral_add_eq 0 γ; rw [zero_add] at h1
    have h2 : ∫ φ in (0 : ℝ)..Real.pi, |Real.sin φ| = ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ :=
      intervalIntegral.integral_congr fun φ hφ ↦ by
        rw [Set.uIcc_of_le Real.pi_pos.le] at hφ
        exact abs_of_nonneg (Real.sin_nonneg_of_mem_Icc hφ)
    have hcomp := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := Real.pi)
      (fun u ↦ |Real.sin u|) γ
    rw [zero_add, add_comm Real.pi γ] at hcomp
    rw [hcomp, ← h1, h2, integral_sin, Real.cos_zero, Real.cos_pi]; norm_num
  have hint_boch : IntegrableOn (fun φ : ℝ ↦ |Real.sin (φ + γ)|) (Set.Ico 0 Real.pi) volume :=
    ((Continuous.continuousOn (by fun_prop)).integrableOn_compact isCompact_Icc).mono_set
      Set.Ico_subset_Icc_self
  have hset_int : ∫ φ in Set.Ico 0 Real.pi, |Real.sin (φ + γ)| = 2 := by
    rw [Measure.restrict_congr_set Ico_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le Real.pi_pos.le, hint_sin]
  simp_rw [hid, ENNReal.ofReal_mul hnorm_pos.le]
  rw [lintegral_const_mul _ (by fun_prop),
    ← ofReal_integral_eq_lintegral_ofReal hint_boch (ae_of_all _ fun _ ↦ abs_nonneg _),
    hset_int, ← ENNReal.ofReal_mul hnorm_pos.le]; ring_nf

/-- **Isotropic Crofton segment-hitting formula.** -/
theorem isotropicCroftonIntensity_normalLineHitSet_segment (rate : ℝ≥0∞)
    (A B : EuclideanSpace ℝ (Fin 2)) :
    isotropicCroftonIntensity rate (normalLineHitSet (segment ℝ A B)) =
      2 * rate * ENNReal.ofReal (dist A B) := by
  rw [isotropicCroftonIntensity_def, croftonIntensity_normalLineHitSet_segment measurable_const,
    lintegral_const_mul _ (by fun_prop)]
  simp_rw [show ∀ φ : ℝ, (B 0 - A 0) * Real.sin φ + (B 1 - A 1) * Real.cos φ =
      (B - A) 0 * Real.sin φ + (B - A) 1 * Real.cos φ from fun _ ↦ rfl]
  rw [lintegral_abs_inner_planarNormalVec_Ico (B - A), ← dist_eq_norm', dist_comm,
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]; ring

/-- Explicit characterization of the horizontal segment `[(x₀, t), (x₀ + l, t)]` for `0 ≤ l`. -/
theorem segment_horizontal_eq (x₀ t : ℝ) {l : ℝ} (hl : 0 ≤ l) :
    segment ℝ (!₂[x₀, t] : EuclideanSpace ℝ (Fin 2)) !₂[x₀ + l, t] =
      {z : EuclideanSpace ℝ (Fin 2) | z 0 ∈ Set.Icc x₀ (x₀ + l) ∧ z 1 = t} := by
  ext z; simp only [segment, Set.mem_ofPred_eq, Set.mem_Icc]
  refine ⟨?_, fun ⟨⟨hlo, hhi⟩, hz1⟩ ↦ ?_⟩
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [show a * x₀ + b * (x₀ + l) = (a + b) * x₀ + b * l by ring,
      show a * t + b * t = (a + b) * t by ring, hab, one_mul, one_mul]
    exact ⟨⟨by linarith [mul_nonneg hb hl], by nlinarith⟩, rfl⟩
  · rcases eq_or_lt_of_le hl with rfl | hl_pos
    · refine ⟨1, 0, zero_le_one, le_rfl, add_zero 1, ?_⟩
      ext i; fin_cases i
      · simp; linarith
      · simp [hz1]
    · let u : ℝ := (z 0 - x₀) / l
      refine ⟨1 - u, u, by dsimp [u]; rw [sub_nonneg, div_le_one hl_pos]; linarith,
        div_nonneg (by linarith) hl, by ring, ?_⟩
      ext i; fin_cases i
      · change (1 - u) * x₀ + u * (x₀ + l) = z 0; dsimp [u]; field_simp [hl_pos.ne']; ring
      · change (1 - u) * t + u * t = z 1; rw [hz1]; ring

/-- **Horizontal secant Crofton formula.** -/
theorem croftonIntensity_normalLineHitSet_horizontal_segment {F : ℝ → ℝ≥0∞} (hF : Measurable F)
    (x₀ t : ℝ) {l : ℝ} (hl : 0 ≤ l) :
    croftonIntensity F
      (normalLineHitSet (segment ℝ (!₂[x₀, t] : EuclideanSpace ℝ (Fin 2)) !₂[x₀ + l, t])) =
      ENNReal.ofReal l *
        ∫⁻ φ in Set.Ioo 0 Real.pi, F φ * ENNReal.ofReal (Real.sin φ) ∂volume := by
  rw [croftonIntensity_normalLineHitSet_segment hF, ← Measure.restrict_congr_set Ioo_ae_eq_Ico]
  have hcongr : ∀ φ ∈ Set.Ioo (0 : ℝ) Real.pi,
      F φ * ENNReal.ofReal |((!₂[x₀ + l, t] : EuclideanSpace ℝ (Fin 2)) 0 -
          (!₂[x₀, t] : EuclideanSpace ℝ (Fin 2)) 0) * Real.sin φ +
        ((!₂[x₀ + l, t] : EuclideanSpace ℝ (Fin 2)) 1 -
          (!₂[x₀, t] : EuclideanSpace ℝ (Fin 2)) 1) * Real.cos φ| =
      ENNReal.ofReal l * (F φ * ENNReal.ofReal (Real.sin φ)) := fun φ hφ ↦ by
    have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_sub_cancel_left, sub_self, zero_mul,
      add_zero, abs_mul, abs_of_nonneg hl, abs_of_pos hsin, ENNReal.ofReal_mul hl]; ring
  rw [setLIntegral_congr_fun measurableSet_Ioo hcongr,
    lintegral_const_mul _ (f := fun φ ↦ F φ * ENNReal.ofReal (Real.sin φ)) (hF.mul (by fun_prop))]

/-- **Isotropic horizontal secant Crofton formula.** -/
theorem isotropicCroftonIntensity_normalLineHitSet_horizontal_segment (rate : ℝ≥0∞)
    (x₀ t : ℝ) {l : ℝ} (hl : 0 ≤ l) :
    isotropicCroftonIntensity rate
      (normalLineHitSet (segment ℝ (!₂[x₀, t] : EuclideanSpace ℝ (Fin 2)) !₂[x₀ + l, t])) =
      2 * rate * ENNReal.ofReal l := by
  rw [isotropicCroftonIntensity_normalLineHitSet_segment,
    show dist (!₂[x₀, t] : EuclideanSpace ℝ (Fin 2)) !₂[x₀ + l, t] = l by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sub_self,
        abs_zero, sq, mul_zero, add_zero]
      rw [show x₀ - (x₀ + l) = -l by ring, abs_neg, abs_of_nonneg hl, Real.sqrt_mul_self hl]]

/-- **Tilted lateral segment `p`-slice interval** for `α ∈ (0, π)`, `h ≥ 0`, and `φ ∈ (α, π)`. -/
theorem setOf_planarNormalLine_inter_tilted_segment_of_mem_Ioo (x₀ t : ℝ) {α h φ : ℝ}
    (hα : α ∈ Set.Ioo 0 Real.pi) (hh : 0 ≤ h) (hφ : φ ∈ Set.Ioo α Real.pi) :
    {p : ℝ | (planarNormalLine φ p ∩
      segment ℝ (!₂[x₀, t] : EuclideanSpace ℝ (Fin 2))
        !₂[x₀ - h * Real.cot α, t + h]).Nonempty} =
      Set.Icc (x₀ * Real.sin φ + t * Real.cos φ - h * Real.sin (φ - α) / Real.sin α)
        (x₀ * Real.sin φ + t * Real.cos φ) := by
  have hsinα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2
  have hsin_sub : 0 < Real.sin (φ - α) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hφ.1]) (by linarith [hα.1, hφ.2])
  have hwidth_nn : 0 ≤ h * Real.sin (φ - α) / Real.sin α :=
    div_nonneg (mul_nonneg hh hsin_sub.le) hsinα.le
  have hend : (x₀ - h * Real.cot α) * Real.sin φ + (t + h) * Real.cos φ =
      x₀ * Real.sin φ + t * Real.cos φ - h * Real.sin (φ - α) / Real.sin α := by
    rw [Real.cot_eq_cos_div_sin, Real.sin_sub]; field_simp [hsinα.ne']; ring
  ext p; rw [Set.mem_ofPred_eq, planarNormalLine_inter_segment_nonempty_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hend]; rw [Set.uIcc_of_ge (by linarith)]

/-- **Tilted lateral segment `p`-width** `h sin(φ - α) / sin α` for `φ ∈ (α, π)`. -/
theorem volume_setOf_planarNormalLine_inter_tilted_segment_of_mem_Ioo (x₀ t : ℝ) {α h φ : ℝ}
    (hα : α ∈ Set.Ioo 0 Real.pi) (hh : 0 ≤ h) (hφ : φ ∈ Set.Ioo α Real.pi) :
    volume {p : ℝ | (planarNormalLine φ p ∩
      segment ℝ (!₂[x₀, t] : EuclideanSpace ℝ (Fin 2))
        !₂[x₀ - h * Real.cot α, t + h]).Nonempty} =
      ENNReal.ofReal (h * Real.sin (φ - α) / Real.sin α) := by
  rw [setOf_planarNormalLine_inter_tilted_segment_of_mem_Ioo x₀ t hα hh hφ, Real.volume_Icc]
  ring_nf

/-- Integrating `croftonIntensity F` over angles `φ ∈ (α, π)` hitting the tilted lateral segment
from `(x₀, t)` to `(x₀ - h cot α, t + h)`. -/
theorem croftonIntensity_tilted_segment_Ioo {F : ℝ → ℝ≥0∞} (hF : Measurable F) (x₀ t : ℝ)
    {α h : ℝ} (hα : α ∈ Set.Ioo 0 Real.pi) (hh : 0 ≤ h) :
    croftonIntensity F {q : ℝ × ℝ | q.1 ∈ Set.Ioo α Real.pi ∧
      (planarNormalLine q.1 q.2 ∩
        segment ℝ (!₂[x₀, t] : EuclideanSpace ℝ (Fin 2))
          !₂[x₀ - h * Real.cot α, t + h]).Nonempty} =
      ∫⁻ φ in Set.Ioo α Real.pi,
        F φ * ENNReal.ofReal (h * Real.sin (φ - α) / Real.sin α) ∂volume := by
  let S := segment ℝ (!₂[x₀, t] : EuclideanSpace ℝ (Fin 2)) !₂[x₀ - h * Real.cot α, t + h]
  have hsub : Set.Ioo α Real.pi ⊆ Set.Ico 0 Real.pi :=
    fun _ hφ ↦ ⟨by linarith [hα.1, hφ.1], hφ.2⟩
  have hm : MeasurableSet {q : ℝ × ℝ | q.1 ∈ Set.Ioo α Real.pi ∧
      (planarNormalLine q.1 q.2 ∩ S).Nonempty} := by
    rw [show {q : ℝ × ℝ | q.1 ∈ Set.Ioo α Real.pi ∧ (planarNormalLine q.1 q.2 ∩ S).Nonempty} =
        normalLineHitSet S ∩ (Set.Ioo α Real.pi ×ˢ Set.univ) by
      ext ⟨φ, p⟩
      simp only [mem_ofPred_eq, mem_inter_iff, mem_normalLineHitSet_iff, mem_prod, mem_univ,
        and_true]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨hsub h1, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ ↦ ⟨h1, h2⟩⟩]
    exact (measurableSet_normalLineHitSet_segment _ _).inter
      (measurableSet_Ioo.prod MeasurableSet.univ)
  rw [croftonIntensity_def, Measure.prod_apply hm,
    lintegral_withDensity_eq_lintegral_mul₀ hF.aemeasurable
      (measurable_measure_prodMk_left hm).aemeasurable]
  simp only [Pi.mul_apply]
  have hind : ∀ φ ∈ Set.Ico 0 Real.pi,
      F φ * volume (Prod.mk φ ⁻¹'
        {q : ℝ × ℝ | q.1 ∈ Set.Ioo α Real.pi ∧ (planarNormalLine q.1 q.2 ∩ S).Nonempty}) =
        (Set.Ioo α Real.pi).indicator
          (fun φ ↦ F φ * ENNReal.ofReal (h * Real.sin (φ - α) / Real.sin α)) φ := fun φ _ ↦ by
    by_cases hφ : φ ∈ Set.Ioo α Real.pi
    · rw [indicator_of_mem hφ, show Prod.mk φ ⁻¹'
          {q : ℝ × ℝ | q.1 ∈ Set.Ioo α Real.pi ∧ (planarNormalLine q.1 q.2 ∩ S).Nonempty} =
          {p : ℝ | (planarNormalLine φ p ∩ S).Nonempty} from
        Set.ext fun _ ↦ ⟨fun hp ↦ hp.2, fun hp ↦ ⟨hφ, hp⟩⟩,
        volume_setOf_planarNormalLine_inter_tilted_segment_of_mem_Ioo x₀ t hα hh hφ]
    · rw [indicator_of_notMem hφ, show Prod.mk φ ⁻¹'
          {q : ℝ × ℝ | q.1 ∈ Set.Ioo α Real.pi ∧ (planarNormalLine q.1 q.2 ∩ S).Nonempty} = ∅ by
        ext p; simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        exact fun h1 _ ↦ hφ h1, measure_empty, mul_zero]
  rw [setLIntegral_congr_fun measurableSet_Ico hind, lintegral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr hsub]

/-- Horizontal secant intersection `x`-coordinate `(p - t cos φ) / sin φ`. -/
@[expose] def secantCoord (t : ℝ) (q : ℝ × ℝ) : ℝ := (q.2 - t * Real.cos q.1) / Real.sin q.1

lemma secantCoord_def (t : ℝ) (q : ℝ × ℝ) :
    secantCoord t q = (q.2 - t * Real.cos q.1) / Real.sin q.1 := by rfl

@[simp, grind =] lemma secantCoord_apply (t φ p : ℝ) :
    secantCoord t (φ, p) = (p - t * Real.cos φ) / Real.sin φ := by rfl

/-- `secantCoord t` is Borel measurable on `ℝ × ℝ`. -/
@[fun_prop] theorem measurable_secantCoord (t : ℝ) : Measurable (secantCoord t) := by
  unfold secantCoord; fun_prop

/-- When `sin φ ≠ 0`, `planarNormalLine φ p` meets `{y = t}` in `{(secantCoord t (φ, p), t)}`. -/
theorem planarNormalLine_inter_horizontal_line_eq_singleton {φ : ℝ} (hsin : Real.sin φ ≠ 0)
    (p t : ℝ) :
    planarNormalLine φ p ∩ {z : EuclideanSpace ℝ (Fin 2) | z 1 = t} =
      {!₂[secantCoord t (φ, p), t]} := by
  ext z; simp only [mem_inter_iff, mem_planarNormalLine_iff, mem_ofPred_eq, mem_singleton_iff,
    secantCoord_apply]
  refine ⟨fun ⟨hline, hz1⟩ ↦ ?_, ?_⟩
  · ext i; fin_cases i
    · change z 0 = (p - t * Real.cos φ) / Real.sin φ
      rw [hz1] at hline; rw [eq_div_iff hsin]; linarith
    · simpa using hz1
  · rintro rfl
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, and_true]; field_simp [hsin]; ring

/-- Marked secant intersection map `Ψ_t(φ, p) = ((p - t cos φ) / sin φ, φ)`. -/
@[expose] def secantMarkMap (t : ℝ) (q : ℝ × ℝ) : ℝ × ℝ := (secantCoord t q, q.1)

lemma secantMarkMap_def (t : ℝ) (q : ℝ × ℝ) : secantMarkMap t q = (secantCoord t q, q.1) := by rfl

@[simp, grind =] lemma secantMarkMap_fst (t : ℝ) (q : ℝ × ℝ) :
    (secantMarkMap t q).1 = secantCoord t q := by rfl

@[simp, grind =] lemma secantMarkMap_snd (t : ℝ) (q : ℝ × ℝ) :
    (secantMarkMap t q).2 = q.1 := by rfl

/-- `secantMarkMap t` is Borel measurable on `ℝ × ℝ`. -/
@[fun_prop] theorem measurable_secantMarkMap (t : ℝ) : Measurable (secantMarkMap t) :=
  (measurable_secantCoord t).prodMk measurable_fst

/-- **Marked secant intensity pushforward.** -/
theorem map_secantMarkMap_restrict_croftonIntensity {F : ℝ → ℝ≥0∞} (hF : Measurable F) (t : ℝ) :
    ((croftonIntensity F).restrict (Set.Ioo 0 Real.pi ×ˢ Set.univ)).map (secantMarkMap t) =
      volume.prod ((volume.restrict (Set.Ioo 0 Real.pi)).withDensity
        fun φ ↦ F φ * ENNReal.ofReal (Real.sin φ)) := by
  rw [restrict_Ioo_prod_univ_croftonIntensity]; ext s hs
  rw [Measure.map_apply (measurable_secantMarkMap t) hs, croftonIntensity_def,
    Measure.prod_apply (measurable_secantMarkMap t hs), Measure.prod_apply_symm hs]
  have hm_fsin : Measurable (fun φ : ℝ ↦ F φ * ENNReal.ofReal (Real.sin φ)) :=
    hF.mul (ENNReal.measurable_ofReal.comp Real.continuous_sin.measurable)
  rw [lintegral_withDensity_eq_lintegral_mul₀ hF.aemeasurable
      (measurable_measure_prodMk_left (measurable_secantMarkMap t hs)).aemeasurable,
    lintegral_withDensity_eq_lintegral_mul₀ hm_fsin.aemeasurable
      (measurable_measure_prodMk_right hs).aemeasurable,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ico]
  simp only [Pi.mul_apply]
  refine setLIntegral_congr_fun measurableSet_Ioo fun φ hφ ↦ ?_
  have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
  rw [show Prod.mk φ ⁻¹' (secantMarkMap t ⁻¹' s) =
      (fun p : ℝ ↦ p + -(t * Real.cos φ)) ⁻¹'
        ((fun u : ℝ ↦ (Real.sin φ)⁻¹ * u) ⁻¹' ((fun x : ℝ ↦ (x, φ)) ⁻¹' s)) by
      ext p; simp only [mem_preimage, secantMarkMap_def, secantCoord_def]
      rw [show (p - t * Real.cos φ) / Real.sin φ =
        (Real.sin φ)⁻¹ * (p + -(t * Real.cos φ)) by ring],
    measure_preimage_add_right volume (-(t * Real.cos φ)),
    Real.volume_preimage_mul_left (inv_ne_zero hsin_pos.ne'), inv_inv, abs_of_pos hsin_pos,
    mul_assoc]

/-- **Marked secant Poisson pushforward.** -/
theorem isPoissonRandomMeasure_map_secantMarkMap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (ℝ × ℝ)} {F : ℝ → ℝ≥0∞} (hF : Measurable F) (t : ℝ)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N
      ((croftonIntensity F).restrict (Set.Ioo 0 Real.pi ×ˢ Set.univ))) :
    TauCeti.Probability.IsPoissonRandomMeasure P (fun ω ↦ (N ω).map (secantMarkMap t))
      (volume.prod ((volume.restrict (Set.Ioo 0 Real.pi)).withDensity
        fun φ ↦ F φ * ENNReal.ofReal (Real.sin φ))) := by
  simpa only [map_secantMarkMap_restrict_croftonIntensity hF t] using
    hN.map (measurable_secantMarkMap t)

/-- Pushing a Poisson random measure of intensity `(croftonIntensity F).restrict ((0, π) × ℝ)`
forward along `secantCoord t` yields a homogeneous 1D Poisson random measure on `ℝ`. -/
theorem isPoissonRandomMeasure_map_secantCoord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (ℝ × ℝ)} {F : ℝ → ℝ≥0∞} (hF : Measurable F) (t : ℝ)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N
      ((croftonIntensity F).restrict (Set.Ioo 0 Real.pi ×ˢ Set.univ))) :
    TauCeti.Probability.IsPoissonRandomMeasure P (fun ω ↦ (N ω).map (secantCoord t))
      ((∫⁻ φ in Set.Ioo 0 Real.pi, F φ * ENNReal.ofReal (Real.sin φ) ∂volume) •
        (volume : Measure ℝ)) := by
  have hmap : ((croftonIntensity F).restrict (Set.Ioo 0 Real.pi ×ˢ Set.univ)).map
      (secantCoord t) =
      (∫⁻ φ in Set.Ioo 0 Real.pi, F φ * ENNReal.ofReal (Real.sin φ) ∂volume) •
        (volume : Measure ℝ) := by
    rw [show secantCoord t = Prod.fst ∘ secantMarkMap t from rfl,
      ← Measure.map_map measurable_fst (measurable_secantMarkMap t),
      map_secantMarkMap_restrict_croftonIntensity hF t]
    ext A hA
    rw [Measure.map_apply measurable_fst hA,
      show Prod.fst ⁻¹' A = A ×ˢ (Set.univ : Set ℝ) by ext ⟨x, y⟩; simp,
      Measure.prod_prod, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, smul_apply,
      smul_eq_mul, mul_comm]
  simpa only [hmap] using hN.map (measurable_secantCoord t)

/-! ### Perpendicular Bisector Pushforwards vs. Isotropic Crofton Lines -/

/-- Half-distance `p_{x₀}(y) = dist x₀ y / 2` from `x₀` to `AffineSubspace.perpBisector x₀ y`. -/
@[expose] def bisectorDist (x₀ y : EuclideanSpace ℝ (Fin 2)) : ℝ := dist x₀ y / 2

lemma bisectorDist_def (x₀ y : EuclideanSpace ℝ (Fin 2)) :
    bisectorDist x₀ y = dist x₀ y / 2 := by rfl

@[simp, grind =] lemma bisectorDist_self (x₀ : EuclideanSpace ℝ (Fin 2)) :
    bisectorDist x₀ x₀ = 0 := by simp [bisectorDist_def]

/-- `bisectorDist x₀ y` is nonnegative. -/
theorem bisectorDist_nonneg (x₀ y : EuclideanSpace ℝ (Fin 2)) : 0 ≤ bisectorDist x₀ y :=
  div_nonneg dist_nonneg zero_le_two

@[simp, grind =] lemma bisectorDist_pos_iff {x₀ y : EuclideanSpace ℝ (Fin 2)} :
    0 < bisectorDist x₀ y ↔ y ≠ x₀ := by
  rw [bisectorDist_def, div_pos_iff_of_pos_right zero_lt_two, dist_pos, ne_comm]

/-- `bisectorDist x₀` is Borel measurable on `ℝ²`. -/
@[fun_prop] theorem measurable_bisectorDist (x₀ : EuclideanSpace ℝ (Fin 2)) :
    Measurable (bisectorDist x₀) := by unfold bisectorDist; fun_prop

/-- The intersection of `Metric.bisectorHalfSpace x₀ y` and `Metric.bisectorHalfSpace y x₀` equals
`AffineSubspace.perpBisector x₀ y`. -/
theorem bisectorHalfSpace_inter_symm_eq_perpBisector (x₀ y : EuclideanSpace ℝ (Fin 2)) :
    Metric.bisectorHalfSpace x₀ y ∩ Metric.bisectorHalfSpace y x₀ =
      (AffineSubspace.perpBisector x₀ y : Set (EuclideanSpace ℝ (Fin 2))) := by
  ext z; simp only [Set.mem_inter_iff, ← Metric.dist_le_dist_iff_mem_bisectorHalfSpace,
    SetLike.mem_coe, AffineSubspace.mem_perpBisector_iff_dist_eq]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge⟩⟩

/-- For `y ≠ x₀`, `frontier (Metric.bisectorHalfSpace x₀ y)` equals
`AffineSubspace.perpBisector x₀ y`. -/
theorem frontier_bisectorHalfSpace_eq_perpBisector {x₀ y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ≠ x₀) :
    frontier (Metric.bisectorHalfSpace x₀ y) =
      (AffineSubspace.perpBisector x₀ y : Set (EuclideanSpace ℝ (Fin 2))) := by
  ext z; rw [frontier, (Metric.isClosed_bisectorHalfSpace x₀ y).closure_eq, Set.mem_sdiff,
    ← Metric.dist_le_dist_iff_mem_bisectorHalfSpace, SetLike.mem_coe,
    AffineSubspace.mem_perpBisector_iff_dist_eq]
  refine ⟨fun ⟨hle, hnot_int⟩ ↦ le_antisymm hle ?_, fun heq ↦ ⟨heq.le, fun hint ↦ ?_⟩⟩
  · by_contra hlt
    exact hnot_int (mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
      ((Metric.isOpen_openBisectorHalfSpace x₀ y).mem_nhds
        (Metric.dist_lt_dist_iff_mem_openBisectorHalfSpace.mp (lt_of_not_ge hlt)))
      (Metric.openBisectorHalfSpace_subset_bisectorHalfSpace x₀ y)))
  · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
    have hnorm_pos : 0 < ‖y - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
    let w : EuclideanSpace ℝ (Fin 2) := z + ((ε / (2 * ‖y - x₀‖)) • (y - x₀))
    have hw_ball : w ∈ Metric.ball z ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      simp only [w, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos hε (mul_pos zero_lt_two hnorm_pos))]
      have : ε / (2 * ‖y - x₀‖) * ‖y - x₀‖ = ε / 2 := by field_simp [hnorm_pos.ne']
      linarith
    have hw_bis := Metric.mem_bisectorHalfSpace_iff.mp (hball hw_ball)
    have hz_bis : 2 * ⟪z, y - x₀⟫ = ‖y‖ ^ 2 - ‖x₀‖ ^ 2 := by
      have h1 := Metric.mem_bisectorHalfSpace_iff.mp
        (Metric.dist_le_dist_iff_mem_bisectorHalfSpace.mp heq.le)
      have h2 := Metric.mem_bisectorHalfSpace_iff.mp
        (Metric.dist_le_dist_iff_mem_bisectorHalfSpace.mp heq.ge)
      rw [show x₀ - y = -(y - x₀) by abel, inner_neg_right] at h2; linarith
    simp only [w, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hw_bis
    linarith [show 0 < ε / (2 * ‖y - x₀‖) * ‖y - x₀‖ ^ 2 by positivity]

private lemma dist_midpoint_left_eq (x₀ y : EuclideanSpace ℝ (Fin 2)) :
    dist x₀ (midpoint ℝ x₀ y) = dist x₀ y / 2 := by
  rw [dist_eq_norm, dist_eq_norm, midpoint_eq_smul_add, invOf_eq_inv,
    show x₀ - (2 : ℝ)⁻¹ • (x₀ + y) = (2 : ℝ)⁻¹ • (x₀ - y) by module,
    norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)]; ring

/-- The Euclidean distance from `x₀` to `AffineSubspace.perpBisector x₀ y` equals
`bisectorDist x₀ y`. -/
@[simp, grind =] theorem infDist_perpBisector_eq_bisectorDist (x₀ y : EuclideanSpace ℝ (Fin 2)) :
    Metric.infDist x₀ (AffineSubspace.perpBisector x₀ y : Set (EuclideanSpace ℝ (Fin 2))) =
      bisectorDist x₀ y := by
  rw [bisectorDist_def]
  refine le_antisymm ((Metric.infDist_le_dist_of_mem
    (AffineSubspace.midpoint_mem_perpBisector x₀ y)).trans_eq (dist_midpoint_left_eq x₀ y)) ?_
  rw [Metric.le_infDist AffineSubspace.perpBisector_nonempty]; intro z hz
  have hzeq : dist z x₀ = dist z y := AffineSubspace.mem_perpBisector_iff_dist_eq.mp hz
  rw [dist_comm z x₀] at hzeq; linarith [dist_triangle x₀ z y]

/-- `AffineSubspace.perpBisector x₀ y` meets `Metric.closedBall x₀ r` iff
`bisectorDist x₀ y ≤ r`. -/
theorem perpBisector_inter_closedBall_nonempty_iff (x₀ y : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    ((AffineSubspace.perpBisector x₀ y : Set (EuclideanSpace ℝ (Fin 2))) ∩
      Metric.closedBall x₀ r).Nonempty ↔ bisectorDist x₀ y ≤ r :=
  ⟨fun ⟨z, hz, hzb⟩ ↦ by
      rw [← infDist_perpBisector_eq_bisectorDist]
      exact (Metric.infDist_le_dist_of_mem hz).trans (Metric.mem_closedBall'.mp hzb),
    fun hle ↦ ⟨midpoint ℝ x₀ y, AffineSubspace.midpoint_mem_perpBisector x₀ y,
      by rwa [Metric.mem_closedBall', dist_midpoint_left_eq]⟩⟩

/-- Polar bisector coordinate map `Φ_{x₀}(y) = (arg(y - x₀), dist x₀ y / 2)` around `x₀ ∈ ℝ²`. -/
@[expose] def bisectorPolarCoord (x₀ y : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ :=
  (Complex.arg (complexEuclideanEquiv.symm (y - x₀)), bisectorDist x₀ y)

lemma bisectorPolarCoord_def (x₀ y : EuclideanSpace ℝ (Fin 2)) :
    bisectorPolarCoord x₀ y =
      (Complex.arg (complexEuclideanEquiv.symm (y - x₀)), bisectorDist x₀ y) := by rfl

@[simp, grind =] lemma bisectorPolarCoord_fst (x₀ y : EuclideanSpace ℝ (Fin 2)) :
    (bisectorPolarCoord x₀ y).1 = Complex.arg (complexEuclideanEquiv.symm (y - x₀)) := by rfl

@[simp, grind =] lemma bisectorPolarCoord_snd (x₀ y : EuclideanSpace ℝ (Fin 2)) :
    (bisectorPolarCoord x₀ y).2 = bisectorDist x₀ y := by rfl

/-- `bisectorPolarCoord x₀` is Borel measurable on `ℝ²`. -/
@[fun_prop] theorem measurable_bisectorPolarCoord (x₀ : EuclideanSpace ℝ (Fin 2)) :
    Measurable (bisectorPolarCoord x₀) :=
  (Complex.measurable_arg.comp (complexEuclideanEquiv.symm.continuous.measurable.comp
    (measurable_id.sub measurable_const))).prodMk (measurable_bisectorDist x₀)

/-- Normal-line representation of `AffineSubspace.perpBisector x₀ y` for `y ≠ x₀`. -/
theorem perpBisector_eq_vadd_planarNormalLine {x₀ y : EuclideanSpace ℝ (Fin 2)} (hy : y ≠ x₀) :
    (AffineSubspace.perpBisector x₀ y : Set (EuclideanSpace ℝ (Fin 2))) =
      x₀ +ᵥ planarNormalLine (Real.pi / 2 - (bisectorPolarCoord x₀ y).1)
        (bisectorPolarCoord x₀ y).2 := by
  let θ := (bisectorPolarCoord x₀ y).1; let p := (bisectorPolarCoord x₀ y).2
  have hp_def : p = dist x₀ y / 2 := rfl
  have hp_pos : 0 < p := bisectorDist_pos_iff.mpr hy
  have hy_polar : y - x₀ = (2 * p) • planarNormalVec (Real.pi / 2 - θ) := by
    rw [planarNormalVec_eq_polarUnitVec, sub_sub_cancel]
    have h := Complex.norm_mul_exp_arg_mul_I (complexEuclideanEquiv.symm (y - x₀))
    have h2 : complexEuclideanEquiv
        ((‖complexEuclideanEquiv.symm (y - x₀)‖ : ℂ) * unitDir θ) = y - x₀ := by
      rw [unitDir_def, show (θ : ℂ) * Complex.I = ↑(Complex.arg _) * Complex.I from rfl, h,
        complexEuclideanEquiv.apply_symm_apply]
    rw [← Complex.real_smul, map_smul, complexEuclideanEquiv_unitDir,
      LinearIsometryEquiv.norm_map] at h2
    rw [show 2 * p = ‖y - x₀‖ by rw [hp_def, dist_comm, dist_eq_norm]; ring]; exact h2.symm
  ext w
  rw [SetLike.mem_coe, AffineSubspace.mem_perpBisector_iff_inner_eq, vsub_eq_sub, vsub_eq_sub,
    hy_polar, real_inner_smul_right, show dist x₀ y = 2 * p by rw [hp_def]; ring]
  have hlin : 2 * p * ⟪w - x₀, planarNormalVec (Real.pi / 2 - θ)⟫ = (2 * p) ^ 2 / 2 ↔
      ⟪w - x₀, planarNormalVec (Real.pi / 2 - θ)⟫ = p :=
    ⟨fun h ↦ by nlinarith, fun h ↦ by rw [h]; ring⟩
  rw [hlin, ← mem_planarNormalLine_iff_inner]
  refine ⟨fun hw ↦ ⟨w - x₀, hw, by simp⟩, fun ⟨u, hu, hwu⟩ ↦ ?_⟩
  dsimp only [vadd_eq_add] at hwu; rw [← hwu, add_sub_cancel_left]; exact hu

/-- Polar inhomogeneous bisector intensity measure on `(-π, π) × (0, ∞)` with density `4 ρ p`. -/
@[expose] def bisectorPolarIntensity (ρ : ℝ≥0∞) : Measure (ℝ × ℝ) :=
  (volume.restrict (Set.Ioo (-Real.pi) Real.pi ×ˢ Set.Ioi (0 : ℝ))).withDensity
    (fun q ↦ 4 * ρ * ENNReal.ofReal q.2)

lemma bisectorPolarIntensity_def (ρ : ℝ≥0∞) :
    bisectorPolarIntensity ρ =
      (volume.restrict (Set.Ioo (-Real.pi) Real.pi ×ˢ Set.Ioi (0 : ℝ))).withDensity
        (fun q ↦ 4 * ρ * ENNReal.ofReal q.2) := by rfl

@[simp, grind =] lemma bisectorPolarIntensity_zero : bisectorPolarIntensity 0 = 0 := by
  simp [bisectorPolarIntensity_def]

/-- Radial inhomogeneous bisector distance intensity measure on `(0, ∞)` with density `8 π ρ p`. -/
@[expose] def bisectorRadialIntensity (ρ : ℝ≥0∞) : Measure ℝ :=
  (volume.restrict (Set.Ioi (0 : ℝ))).withDensity
    (fun p ↦ 8 * ENNReal.ofReal Real.pi * ρ * ENNReal.ofReal p)

lemma bisectorRadialIntensity_def (ρ : ℝ≥0∞) :
    bisectorRadialIntensity ρ =
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity
        (fun p ↦ 8 * ENNReal.ofReal Real.pi * ρ * ENNReal.ofReal p) := by rfl

@[simp, grind =] lemma bisectorRadialIntensity_zero : bisectorRadialIntensity 0 = 0 := by
  simp [bisectorRadialIntensity_def]

private lemma map_bisectorPolarCoord_volume (x₀ : EuclideanSpace ℝ (Fin 2)) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).map (bisectorPolarCoord x₀) =
      (volume.restrict (Set.Ioo (-Real.pi) Real.pi ×ˢ Set.Ioi (0 : ℝ))).withDensity
        (fun q ↦ 4 * ENNReal.ofReal q.2) := by
  refine Measure.ext_of_lintegral _ fun g hg ↦ ?_
  let Φ : EuclideanSpace ℝ (Fin 2) → ℂ := fun y ↦ complexEuclideanEquiv.symm (y - x₀)
  have hΦ_mp : MeasurePreserving Φ volume volume :=
    complexEuclideanEquiv.symm.measurePreserving.comp (measurePreserving_sub_right volume x₀)
  rw [lintegral_map hg (measurable_bisectorPolarCoord x₀)]
  simp_rw [show ∀ y, bisectorPolarCoord x₀ y = (Complex.arg (Φ y), ‖Φ y‖ / 2) from fun y ↦ by
    rw [bisectorPolarCoord_def, bisectorDist_def, dist_comm, dist_eq_norm,
      ← complexEuclideanEquiv.symm.norm_map (y - x₀)]]
  rw [hΦ_mp.lintegral_comp (f := fun z : ℂ ↦ g (Complex.arg z, ‖z‖ / 2))
      (hg.comp (Complex.measurable_arg.prodMk (measurable_norm.div_const 2))),
    ← Complex.lintegral_comp_polarCoord_symm]
  have hpol_congr : ∀ q ∈ polarCoord.target,
      ENNReal.ofReal q.1 • g (Complex.arg (Complex.polarCoord.symm q),
        ‖Complex.polarCoord.symm q‖ / 2) = ENNReal.ofReal q.1 * g (q.2, q.1 / 2) := fun q hq ↦ by
    have hrinv := Complex.polarCoord.right_inv (show q ∈ Complex.polarCoord.target from hq)
    rw [Complex.polarCoord_apply] at hrinv
    obtain ⟨h1, h2⟩ := Prod.mk.inj hrinv; rw [h1, h2, smul_eq_mul]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hpol_congr, polarCoord_target]
  have hswap := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ))).setLIntegral_comp_emb MeasurableEquiv.prodComm.measurableEmbedding
    (fun q : ℝ × ℝ ↦ ENNReal.ofReal q.1 * g (q.2, q.1 / 2))
    (Set.Ioo (-Real.pi) Real.pi ×ˢ Set.Ioi (0 : ℝ))
  rw [Set.image_swap_prod] at hswap
  change (∫⁻ q in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal q.1 * g (q.2, q.1 / 2) ∂((volume : Measure ℝ).prod volume)) = _; rw [← hswap]
  let f₁ : ℝ × ℝ → ℝ≥0∞ := (Set.Ioo (-Real.pi) Real.pi ×ˢ Set.Ioi (0 : ℝ)).indicator
    (fun u ↦ ENNReal.ofReal u.2 * g (u.1, u.2 / 2))
  let f₂ : ℝ × ℝ → ℝ≥0∞ := (Set.Ioo (-Real.pi) Real.pi ×ˢ Set.Ioi (0 : ℝ)).indicator
    (fun u ↦ 4 * ENNReal.ofReal u.2 * g u)
  have hf₁ : Measurable f₁ := ((ENNReal.measurable_ofReal.comp measurable_snd).mul
    (hg.comp (measurable_fst.prodMk (measurable_snd.div_const 2)))).indicator
      (measurableSet_Ioo.prod measurableSet_Ioi)
  have hf₂ : Measurable f₂ :=
    ((show Measurable fun u : ℝ × ℝ ↦ 4 * ENNReal.ofReal u.2 by fun_prop).mul hg).indicator
      (measurableSet_Ioo.prod measurableSet_Ioi)
  rw [lintegral_withDensity_eq_lintegral_mul₀
      (show Measurable fun q : ℝ × ℝ ↦ 4 * ENNReal.ofReal q.2 by fun_prop).aemeasurable
      hg.aemeasurable]
  simp only [Pi.mul_apply, Prod.fst_swap, Prod.snd_swap]
  rw [← lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioi),
    ← lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioi),
    show (∫⁻ u, f₁ u ∂((volume : Measure ℝ).prod volume)) = ∫⁻ θ, ∫⁻ r, f₁ (θ, r) ∂volume ∂volume
      from lintegral_prod f₁ hf₁.aemeasurable,
    show (∫⁻ u, f₂ u ∂(volume : Measure (ℝ × ℝ))) = ∫⁻ θ, ∫⁻ p, f₂ (θ, p) ∂volume ∂volume
      from lintegral_prod f₂ hf₂.aemeasurable]
  refine lintegral_congr fun θ ↦ ?_
  by_cases hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi
  · let φ₁ : ℝ → ℝ≥0∞ := (Set.Ioi (0 : ℝ)).indicator (fun r ↦ ENNReal.ofReal r * g (θ, r / 2))
    have hφ₁_meas : Measurable φ₁ := (ENNReal.measurable_ofReal.mul
      (hg.comp ((measurable_const (a := θ)).prodMk (measurable_id.div_const 2)))).indicator
        measurableSet_Ioi
    rw [show (fun r : ℝ ↦ f₁ (θ, r)) = φ₁ by
        ext r; by_cases hr : r ∈ Set.Ioi (0 : ℝ) <;> simp [f₁, φ₁, hθ, hr],
      show (fun p : ℝ ↦ f₂ (θ, p)) =
          (Set.Ioi (0 : ℝ)).indicator (fun p ↦ 4 * ENNReal.ofReal p * g (θ, p)) by
        ext p; by_cases hp : p ∈ Set.Ioi (0 : ℝ) <;> simp [f₂, hθ, hp]]
    have hm_mul2 : Measurable (fun x : ℝ ↦ 2 * x) := by fun_prop
    conv_lhs => rw [← Real.smul_map_volume_mul_left (two_ne_zero : (2 : ℝ) ≠ 0)]
    rw [lintegral_smul_measure, lintegral_map hφ₁_meas hm_mul2, smul_eq_mul,
      ← lintegral_const_mul _ (f := fun a ↦ φ₁ (2 * a)) (hφ₁_meas.comp hm_mul2)]
    refine lintegral_congr fun p ↦ ?_
    by_cases hp : 0 < p
    · simp only [φ₁, mem_Ioi, show 0 < 2 * p by linarith, hp, indicator_of_mem,
        show 2 * p / 2 = p by ring, show ENNReal.ofReal |(2 : ℝ)| = 2 by norm_num,
        ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]; ring
    · simp [φ₁, mem_Ioi, hp, show ¬ (0 < 2 * p) by linarith]
  · simp [f₁, f₂, hθ]

/-- **Polar perpendicular-bisector intensity pushforward.** -/
theorem map_bisectorPolarCoord_restrict_compl_singleton (ρ : ℝ≥0∞)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    (((ρ • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).restrict {x₀}ᶜ).map
      (bisectorPolarCoord x₀)) = bisectorPolarIntensity ρ := by
  have hae : ({x₀}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) =ᵐ[ρ • volume] Set.univ :=
    ae_eq_univ.mpr (by simp)
  rw [Measure.restrict_congr_set hae, Measure.restrict_univ]; ext s hs
  rw [Measure.map_apply (measurable_bisectorPolarCoord x₀) hs, smul_apply,
    ← Measure.map_apply (measurable_bisectorPolarCoord x₀) hs, map_bisectorPolarCoord_volume x₀,
    bisectorPolarIntensity_def, withDensity_apply _ hs, withDensity_apply _ hs, smul_eq_mul,
    ← lintegral_const_mul ρ (f := fun q : ℝ × ℝ ↦ 4 * ENNReal.ofReal q.2) (by fun_prop)]
  exact lintegral_congr fun _ ↦ by ring

/-- **Radial perpendicular-bisector distance intensity pushforward.** -/
theorem map_bisectorDist_restrict_compl_singleton (ρ : ℝ≥0∞) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    (((ρ • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).restrict {x₀}ᶜ).map
      (bisectorDist x₀)) = bisectorRadialIntensity ρ := by
  rw [show bisectorDist x₀ = Prod.snd ∘ bisectorPolarCoord x₀ from rfl,
    ← Measure.map_map measurable_snd (measurable_bisectorPolarCoord x₀),
    map_bisectorPolarCoord_restrict_compl_singleton, bisectorPolarIntensity_def,
    bisectorRadialIntensity_def]; ext A hA
  rw [Measure.map_apply measurable_snd hA, withDensity_apply _ (measurable_snd hA),
    withDensity_apply _ hA]
  let g : ℝ × ℝ → ℝ≥0∞ := (Set.Ioo (-Real.pi) Real.pi ×ˢ (Set.Ioi (0 : ℝ) ∩ A)).indicator
    (fun q ↦ 4 * ρ * ENNReal.ofReal q.2)
  have hg : Measurable g :=
    (show Measurable fun q : ℝ × ℝ ↦ 4 * ρ * ENNReal.ofReal q.2 by fun_prop).indicator
      (measurableSet_Ioo.prod (measurableSet_Ioi.inter hA))
  rw [Measure.restrict_restrict (measurable_snd hA), inter_comm,
    show Set.Ioo (-Real.pi) Real.pi ×ˢ Set.Ioi (0 : ℝ) ∩ Prod.snd ⁻¹' A =
        Set.Ioo (-Real.pi) Real.pi ×ˢ (Set.Ioi (0 : ℝ) ∩ A) by ext ⟨θ, p⟩; simp [and_assoc],
    ← lintegral_indicator (measurableSet_Ioo.prod (measurableSet_Ioi.inter hA)),
    show (∫⁻ q, g q ∂(volume : Measure (ℝ × ℝ))) = ∫⁻ p, ∫⁻ θ, g (θ, p) ∂volume ∂volume from
      lintegral_prod_symm g hg.aemeasurable,
    Measure.restrict_restrict hA, inter_comm A (Set.Ioi 0),
    ← lintegral_indicator (measurableSet_Ioi.inter hA)]
  refine lintegral_congr fun p ↦ ?_; by_cases hp : p ∈ Set.Ioi (0 : ℝ) ∩ A
  · rw [show (fun θ : ℝ ↦ g (θ, p)) =
          (Set.Ioo (-Real.pi) Real.pi).indicator (fun _ ↦ 4 * ρ * ENNReal.ofReal p) by
        ext θ; by_cases hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi <;> simp [g, hθ, hp],
      lintegral_indicator_const measurableSet_Ioo, indicator_of_mem hp, Real.volume_Ioo,
      show Real.pi - -Real.pi = 2 * Real.pi by ring, ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_ofNat]; ring
  · simp [g, hp]

/-- For `r ≥ 0`, `bisectorRadialIntensity ρ (Set.Iic r) = ρ * ENNReal.ofReal (4 * π * r^2)`. -/
theorem bisectorRadialIntensity_Iic (ρ : ℝ≥0∞) {r : ℝ} (hr : 0 ≤ r) :
    bisectorRadialIntensity ρ (Set.Iic r) = ρ * ENNReal.ofReal (4 * Real.pi * r ^ 2) := by
  rw [bisectorRadialIntensity_def, withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, inter_comm, Set.Ioi_inter_Iic,
    lintegral_const_mul _ ENNReal.measurable_ofReal]
  have hint_id : ∫ p in (0 : ℝ)..r, p = r ^ 2 / 2 := by rw [integral_id]; ring
  have hint_boch : IntegrableOn (fun p : ℝ ↦ p) (Set.Ioc 0 r) volume :=
    (continuous_id.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) r)] fun p : ℝ ↦ p := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with p hp using hp.1.le
  rw [← ofReal_integral_eq_lintegral_ofReal hint_boch hnn,
    ← intervalIntegral.integral_of_le hr, hint_id]
  have hpi : 8 * ENNReal.ofReal Real.pi = ENNReal.ofReal (8 * Real.pi) := by
    rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
  rw [hpi, mul_right_comm _ ρ, ← ENNReal.ofReal_mul (by positivity), mul_comm _ ρ]
  congr 2; ring

/-- For `r ≥ 0`, `bisectorPolarIntensity ρ {q | q.2 ≤ r} = ρ * ENNReal.ofReal (4 * π * r^2)`. -/
theorem bisectorPolarIntensity_snd_le (ρ : ℝ≥0∞) {r : ℝ} (hr : 0 ≤ r) :
    bisectorPolarIntensity ρ {q : ℝ × ℝ | q.2 ≤ r} =
      ρ * ENNReal.ofReal (4 * Real.pi * r ^ 2) := by
  rw [show bisectorPolarIntensity ρ {q : ℝ × ℝ | q.2 ≤ r} = bisectorRadialIntensity ρ (Set.Iic r)
      by rw [← map_bisectorPolarCoord_restrict_compl_singleton ρ 0,
        ← map_bisectorDist_restrict_compl_singleton ρ 0,
        show bisectorDist 0 = Prod.snd ∘ bisectorPolarCoord 0 from rfl,
        ← Measure.map_map measurable_snd (measurable_bisectorPolarCoord 0),
        Measure.map_apply measurable_snd measurableSet_Iic]; rfl,
    bisectorRadialIntensity_Iic ρ hr]

/-- `isotropicCroftonIntensity rate` assigns mass `rate * ENNReal.ofReal (2 * π * r)` to
`normalLineHitSet (Metric.closedBall 0 r)` (zero when `r ≤ 0`). -/
theorem isotropicCroftonIntensity_normalLineHitSet_closedBall_zero (rate : ℝ≥0∞) (r : ℝ) :
    isotropicCroftonIntensity rate
      (normalLineHitSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r)) =
      rate * ENNReal.ofReal (2 * Real.pi * r) := by
  rw [normalLineHitSet_closedBall_zero, isotropicCroftonIntensity_def, croftonIntensity_prod,
    withDensity_const, smul_apply, Measure.restrict_apply_self, Real.volume_Ico, sub_zero,
    Real.volume_Icc, show r - -r = 2 * r by ring, smul_eq_mul, mul_assoc,
    ← ENNReal.ofReal_mul Real.pi_pos.le]
  congr 2; ring

section BisectorPoissonComparison

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Inhomogeneous Poisson perpendicular-bisector process.** -/
theorem isPoissonRandomMeasure_map_bisectorPolarCoord
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2))} (ρ : ℝ≥0∞) (x₀ : EuclideanSpace ℝ (Fin 2))
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M
      (ρ • (volume : Measure (EuclideanSpace ℝ (Fin 2))))) :
    TauCeti.Probability.IsPoissonRandomMeasure P
      (fun ω ↦ ((M ω).restrict {x₀}ᶜ).map (bisectorPolarCoord x₀)) (bisectorPolarIntensity ρ) := by
  simpa only [map_bisectorPolarCoord_restrict_compl_singleton] using
    (hM.restrict (measurableSet_singleton x₀).compl).map (measurable_bisectorPolarCoord x₀)

/-- Pushing `(M ω).restrict {x₀}ᶜ` forward along `bisectorDist x₀` yields a Poisson random measure
of intensity `bisectorRadialIntensity ρ`. -/
theorem isPoissonRandomMeasure_map_bisectorDist
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2))} (ρ : ℝ≥0∞) (x₀ : EuclideanSpace ℝ (Fin 2))
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M
      (ρ • (volume : Measure (EuclideanSpace ℝ (Fin 2))))) :
    TauCeti.Probability.IsPoissonRandomMeasure P
      (fun ω ↦ ((M ω).restrict {x₀}ᶜ).map (bisectorDist x₀)) (bisectorRadialIntensity ρ) := by
  simpa only [map_bisectorDist_restrict_compl_singleton] using
    (hM.restrict (measurableSet_singleton x₀).compl).map (measurable_bisectorDist x₀)

/-- **Expected count of perpendicular bisectors within distance `r` (`ℝ≥0∞` form).** -/
theorem lintegral_bisectorPolarCoord_count_le
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2))} (ρ : ℝ≥0∞) (x₀ : EuclideanSpace ℝ (Fin 2))
    {r : ℝ} (hr : 0 ≤ r)
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M
      (ρ • (volume : Measure (EuclideanSpace ℝ (Fin 2))))) :
    (∫⁻ ω, (((M ω).restrict {x₀}ᶜ).map (bisectorPolarCoord x₀)) {q : ℝ × ℝ | q.2 ≤ r} ∂P) =
      ρ * ENNReal.ofReal (4 * Real.pi * r ^ 2) := by
  have hP := isPoissonRandomMeasure_map_bisectorPolarCoord ρ x₀ hM
  have hm : MeasurableSet {q : ℝ × ℝ | q.2 ≤ r} := measurableSet_Iic.preimage measurable_snd
  have hbind := Measure.bind_apply (m := P)
    (f := fun ω ↦ ((M ω).restrict {x₀}ᶜ).map (bisectorPolarCoord x₀)) hm hP.measurable.aemeasurable
  rw [← hbind, hP.bind_eq, bisectorPolarIntensity_snd_le ρ hr]

/-- **Expected count of perpendicular bisectors within distance `r` (real Bochner form).** -/
theorem integral_real_bisectorPolarCoord_count_le
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2))} (ρ : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin 2))
    {r : ℝ} (hr : 0 ≤ r) (hM : TauCeti.Probability.IsPoissonRandomMeasure P M
      ((ρ : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin 2))))) :
    (∫ ω, (((M ω).restrict {x₀}ᶜ).map (bisectorPolarCoord x₀)).real {q : ℝ × ℝ | q.2 ≤ r} ∂P) =
      4 * Real.pi * (ρ : ℝ) * r ^ 2 := by
  have hP := isPoissonRandomMeasure_map_bisectorPolarCoord (ρ : ℝ≥0∞) x₀ hM
  have hfin : bisectorPolarIntensity (ρ : ℝ≥0∞) {q : ℝ × ℝ | q.2 ≤ r} < ∞ := by
    rw [bisectorPolarIntensity_snd_le (ρ : ℝ≥0∞) hr]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top
  rw [integral_measureReal_eq_of_lt_top (S := {q : ℝ × ℝ | q.2 ≤ r}) hP
      (measurableSet_Iic.preimage measurable_snd) hfin,
    measureReal_def, bisectorPolarIntensity_snd_le (ρ : ℝ≥0∞) hr, ENNReal.toReal_mul,
    ENNReal.coe_toReal, ENNReal.toReal_ofReal (by positivity)]; ring

/-- **Expected count of isotropic Crofton lines within distance `r` of `0` (`ℝ≥0∞` form).** -/
theorem lintegral_isotropicCrofton_count_closedBall_zero {N : Ω → Measure (ℝ × ℝ)}
    (rate : ℝ≥0∞) (r : ℝ)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (isotropicCroftonIntensity rate)) :
    (∫⁻ ω, N ω (normalLineHitSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r)) ∂P) =
      rate * ENNReal.ofReal (2 * Real.pi * r) := by
  have hm : MeasurableSet (normalLineHitSet (Metric.closedBall 0 r)) := by
    rw [normalLineHitSet_closedBall_zero]; exact measurableSet_Ico.prod measurableSet_Icc
  rw [← Measure.bind_apply hm hN.measurable.aemeasurable, hN.bind_eq,
    isotropicCroftonIntensity_normalLineHitSet_closedBall_zero rate r]

/-- **Expected count of isotropic Crofton lines within distance `r` of `0` (real Bochner form).** -/
theorem integral_real_isotropicCrofton_count_closedBall_zero {N : Ω → Measure (ℝ × ℝ)}
    (rate : ℝ≥0) {r : ℝ} (hr : 0 ≤ r) (hN : TauCeti.Probability.IsPoissonRandomMeasure P N
      (isotropicCroftonIntensity (rate : ℝ≥0∞))) :
    (∫ ω, (N ω).real (normalLineHitSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r)) ∂P) =
      2 * Real.pi * (rate : ℝ) * r := by
  have hm : MeasurableSet (normalLineHitSet (Metric.closedBall 0 r)) := by
    rw [normalLineHitSet_closedBall_zero]; exact measurableSet_Ico.prod measurableSet_Icc
  have hfin : isotropicCroftonIntensity (rate : ℝ≥0∞)
      (normalLineHitSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r)) < ∞ := by
    rw [isotropicCroftonIntensity_normalLineHitSet_closedBall_zero]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top
  rw [integral_measureReal_eq_of_lt_top hN hm hfin, measureReal_def,
    isotropicCroftonIntensity_normalLineHitSet_closedBall_zero, ENNReal.toReal_mul,
    ENNReal.coe_toReal, ENNReal.toReal_ofReal (by positivity)]; ring

end BisectorPoissonComparison

/-- **Quadratic-vs-linear radial incompatibility (real form).** For `ρ > 0`, no constant `lam ≥ 0`
matches `4 * π * ρ * r^2 = 2 * π * lam * r` across all `r > 0`. -/
theorem not_exists_isotropic_rate_eq_bisector_expected_count_real {ρ : ℝ} (hρ : 0 < ρ) :
    ¬ ∃ lam : ℝ, 0 ≤ lam ∧ ∀ r : ℝ, 0 < r →
      4 * Real.pi * ρ * r ^ 2 = 2 * Real.pi * lam * r := by
  rintro ⟨lam, _, hmatch⟩
  have h1 := hmatch 1 zero_lt_one; have h2 := hmatch 2 zero_lt_two
  have hpi : 0 < Real.pi * ρ := mul_pos Real.pi_pos hρ; nlinarith

/-- **Quadratic-vs-linear radial incompatibility (`ℝ≥0∞` measure form).** For `0 < ρ < ∞`, no
constant `lam : ℝ≥0∞` equalizes `bisectorPolarIntensity ρ {q | q.2 ≤ r}` and
`isotropicCroftonIntensity lam (normalLineHitSet (Metric.closedBall 0 r))` across all `r > 0`. -/
theorem not_exists_isotropicCroftonIntensity_eq_bisectorPolarIntensity {ρ : ℝ≥0∞}
    (hρ0 : 0 < ρ) (hρtop : ρ ≠ ∞) :
    ¬ ∃ lam : ℝ≥0∞, ∀ r : ℝ, 0 < r →
      bisectorPolarIntensity ρ {q : ℝ × ℝ | q.2 ≤ r} =
        isotropicCroftonIntensity lam
          (normalLineHitSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r)) := by
  rintro ⟨lam, hmatch⟩
  have h1 := hmatch 1 zero_lt_one; have h2 := hmatch 2 zero_lt_two
  rw [bisectorPolarIntensity_snd_le ρ zero_le_one,
    isotropicCroftonIntensity_normalLineHitSet_closedBall_zero lam 1] at h1
  rw [bisectorPolarIntensity_snd_le ρ zero_le_two,
    isotropicCroftonIntensity_normalLineHitSet_closedBall_zero lam 2] at h2
  have h2pi_pos : 0 < ENNReal.ofReal (2 * Real.pi * 1) := ENNReal.ofReal_pos.mpr (by positivity)
  have hlam_ne_top : lam ≠ ∞ := fun htop ↦ by
    rw [htop, ENNReal.top_mul h2pi_pos.ne'] at h1
    exact (ENNReal.mul_ne_top hρtop ENNReal.ofReal_ne_top) h1
  have hρ_pos : 0 < ρ.toReal := ENNReal.toReal_pos hρ0.ne' hρtop
  have h1r := congrArg ENNReal.toReal h1; have h2r := congrArg ENNReal.toReal h2
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)] at h1r h2r
  have hpi : 0 < Real.pi * ρ.toReal := mul_pos Real.pi_pos hρ_pos; nlinarith

/-- Concrete planar witness realizing both the unit-rate isotropic Poisson line process on
`[0, π) × ℝ` and the unit-rate planar Poisson bisector process around `0 ∈ ℝ²`. -/
theorem exists_planar_poisson_line_and_bisector_separation :
    ∃ (P₁ : Measure (Measure (ℝ × ℝ))) (P₂ : Measure (Measure (EuclideanSpace ℝ (Fin 2)))),
      TauCeti.Probability.IsPoissonRandomMeasure P₁ id (isotropicCroftonIntensity 1) ∧
      TauCeti.Probability.IsPoissonRandomMeasure P₂ id
        (volume : Measure (EuclideanSpace ℝ (Fin 2))) ∧
      (∫ ω, ω.real (normalLineHitSet
        (segment ℝ (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) !₂[1, 0])) ∂P₁) = 2 ∧
      (∫ ω, ω.real (normalLineHitSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) ∂P₁) =
        2 * Real.pi ∧
      (∫ ω, ((ω.restrict {(0 : EuclideanSpace ℝ (Fin 2))}ᶜ).map (bisectorPolarCoord 0)).real
        {q : ℝ × ℝ | q.2 ≤ 1} ∂P₂) = 4 * Real.pi ∧
      (∫ ω, ((ω.restrict {(0 : EuclideanSpace ℝ (Fin 2))}ᶜ).map (bisectorPolarCoord 0)).real
        {q : ℝ × ℝ | q.2 ≤ 2} ∂P₂) = 16 * Real.pi := by
  let P₁ := (isotropicCroftonIntensity ((1 : ℝ≥0) : ℝ≥0∞)).poissonLaw
  let P₂ := (volume : Measure (EuclideanSpace ℝ (Fin 2))).poissonLaw
  have hP₁ : TauCeti.Probability.IsPoissonRandomMeasure P₁ id
      (isotropicCroftonIntensity ((1 : ℝ≥0) : ℝ≥0∞)) :=
    TauCeti.Probability.isPoissonRandomMeasure_poissonLaw _
  have hP₂ : TauCeti.Probability.IsPoissonRandomMeasure P₂ id
      (((1 : ℝ≥0) : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin 2)))) := by
    rw [ENNReal.coe_one, one_smul]; exact TauCeti.Probability.isPoissonRandomMeasure_poissonLaw _
  have hseg_eq : isotropicCroftonIntensity 1
      (normalLineHitSet (segment ℝ (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) !₂[1, 0])) = 2 := by
    simpa using isotropicCroftonIntensity_normalLineHitSet_horizontal_segment 1 0 0 zero_le_one
  have hseg_int : (∫ ω, ω.real (normalLineHitSet
      (segment ℝ (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) !₂[1, 0])) ∂P₁) = 2 := by
    have hm := measurableSet_normalLineHitSet_segment (!₂[(0 : ℝ), 0]) !₂[1, 0]
    have hfin : isotropicCroftonIntensity ((1 : ℝ≥0) : ℝ≥0∞) (normalLineHitSet
        (segment ℝ (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) !₂[1, 0])) < ∞ := by
      rw [ENNReal.coe_one, hseg_eq]; norm_num
    have h := integral_measureReal_eq_of_lt_top hP₁ hm hfin
    rw [measureReal_def, ENNReal.coe_one, hseg_eq] at h; simpa using h
  refine ⟨P₁, P₂, by simpa using hP₁, by simpa using hP₂, hseg_int,
    by simpa using integral_real_isotropicCrofton_count_closedBall_zero 1 zero_le_one hP₁,
    by simpa using integral_real_bisectorPolarCoord_count_le 1 0 zero_le_one hP₂, ?_⟩
  have h := integral_real_bisectorPolarCoord_count_le 1 0 zero_le_two hP₂
  norm_num at h ⊢; linarith

end ProbabilityTheory

end
