/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.ConjugateIndex
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Filter.Extr
public import TauCeti.Geometry.Manifold.Riemannian.Energy
public import TauCeti.MeasureTheory.Measure.FrechetMean.Basic

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.FirstVariation.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance

/-!
# Injectivity Ball, Canonical Ball Logarithm, and Karcher First Variation

For a point `p` of a smooth finite-dimensional Riemannian manifold `M`, the *injectivity ball*
`RiemannianGeometry.injectivityBall I M p` is the union of all open tangent balls
`Metric.ball 0 r` (`0 < r`) that are normal domains at `p`. On a complete boundaryless Riemannian
manifold, the cut-time injectivity radius `TauCeti.Manifold.injectivityRadiusAt I M p` coincides
with the supremum of `ENNReal.ofReal r` over all normal tangent balls `Metric.ball 0 r`
(`RiemannianGeometry.injectivityRadiusAt_eq_iSup_isNormalDomain_ball`). Because centered open balls
in a normed space are totally ordered by inclusion, `injectivityBall I M p` is a convex normal
domain, equals `{v | ‖v‖ₑ < injectivityRadiusAt I M p}`, and maps diffeomorphically under
`riemannianExp I M p` onto `Metric.eball p (injectivityRadiusAt I M p)`.

The *canonical ball logarithm* `RiemannianGeometry.riemannianBallLog I M p` is the Riemannian
logarithm relative to `injectivityBall I M p`; on `Metric.eball p (injectivityRadiusAt I M p)` it
smoothly inverts `riemannianExp I M p` and computes Riemannian distance via `‖log_p q‖`.

Finally, using the first variation of Riemannian energy along radial-geodesic variations
`(t, s) ↦ exp_μ ((1 - s) • (t • v) + s • log_μ x)`, this module establishes the pointwise
derivative `-⟪v, log_μ x⟫`, the quadratic energy upper bound `dist (exp_μ (t • v)) x ^ 2 ≤ 2 E`,
uniform derivative bounds on concentric normal sub-balls, and **Karcher first-order optimality**:
any local or global minimizer `μ` of `p ↦ ∫ x, dist p x ^ 2 ∂Q` — and in particular any quadratic
Fréchet barycenter `TauCeti.IsFrechetBarycenter 2 Q μ` — for a finite measure `Q` supported
`Q`-a.e. in `Metric.eball μ (ENNReal.ofReal r)` (`0 < r`,
`ENNReal.ofReal r < injectivityRadiusAt I M μ`) satisfies `∫ x, riemannianBallLog I M μ x ∂Q = 0`.

## Main declarations

* `RiemannianGeometry.injectivityBall`, `RiemannianGeometry.injectivityBall_def`,
  `RiemannianGeometry.mem_injectivityBall_iff_exists`,
  `RiemannianGeometry.isNormalDomain_injectivityBall`,
  `RiemannianGeometry.zero_mem_injectivityBall`,
  `RiemannianGeometry.convex_injectivityBall`:
  the maximal normal tangent ball in `T_p M` and its normal-domain and convexity properties.
* `RiemannianGeometry.exists_radius_btwn_of_lt`,
  `RiemannianGeometry.zero_lt_injectivityRadiusAt`,
  `RiemannianGeometry.injectivityRadiusAt_eq_iSup_isNormalDomain_ball`,
  `RiemannianGeometry.mem_injectivityBall_iff`,
  `RiemannianGeometry.mem_injectivityBall_iff_ofReal`,
  `RiemannianGeometry.ball_subset_injectivityBall_iff`,
  `RiemannianGeometry.closedBall_subset_injectivityBall_of_lt`,
  `RiemannianGeometry.isNormalDomain_ball_of_le`,
  `RiemannianGeometry.isNormalDomain_ball_iff`,
  `RiemannianGeometry.isCompact_riemannianExp_image_closedBall_of_lt`:
  normal-ball characterization of `TauCeti.Manifold.injectivityRadiusAt`.
* `RiemannianGeometry.image_injectivityBall`,
  `RiemannianGeometry.image_riemannianExp_ball_of_le`:
  identification of exponential images of normal balls with metric balls.
* `RiemannianGeometry.riemannianBallLog`, `RiemannianGeometry.riemannianBallLog_def`,
  `RiemannianGeometry.riemannianBallLog_riemannianExp`,
  `RiemannianGeometry.riemannianBallLog_self`,
  `RiemannianGeometry.riemannianBallLog_eq_riemannianLog`,
  `RiemannianGeometry.riemannianBallLog_mem`,
  `RiemannianGeometry.enorm_riemannianBallLog_lt`,
  `RiemannianGeometry.riemannianExp_riemannianBallLog`,
  `RiemannianGeometry.edist_eq_enorm_riemannianBallLog`,
  `RiemannianGeometry.contMDiffOn_riemannianBallLog`,
  `RiemannianGeometry.continuousOn_riemannianBallLog`,
  `RiemannianGeometry.dist_eq_norm_riemannianBallLog`:
  canonical ball logarithm and its inverse, distance, regularity, and restriction API.
* `RiemannianGeometry.hasDerivAt_energy_riemannianBallLog`,
  `RiemannianGeometry.exists_uniform_hasDerivAt_energy_riemannianBallLog`,
  `RiemannianGeometry.dist_riemannianExp_sq_le_energy`,
  `RiemannianGeometry.two_mul_energy_riemannianBallLog_zero`,
  `RiemannianGeometry.integral_riemannianBallLog_eq_zero_of_isLocalMin_dist_sq`,
  `RiemannianGeometry.integral_riemannianBallLog_eq_zero_of_isMin_dist_sq`,
  `RiemannianGeometry.integral_riemannianBallLog_eq_zero_of_isFrechetBarycenter`:
  normal-ball first variation of squared distance and Karcher first-order optimality.

## References

* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992, Ch. 3, §3 and Ch. 13, §2.
* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176, 2018, Ch. 6 & 10.
* H. Karcher, *Riemannian center of mass and mollifier smoothing*, Comm. Pure Appl. Math. 30
  (1977), 509–541.
* Meshal Abuqrais, Davide Pigoli, *A Riemannian covariance for manifold-valued data*,
  arXiv:2410.06164 (2024) (source licensed under CC BY 4.0).
-/

public section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Set
open TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

noncomputable section

namespace RiemannianGeometry

section InjectivityBall

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I M) in
/-- The **injectivity ball** at `p` in `T_p M`: the union of all open tangent balls
`Metric.ball (0 : TangentSpace I p) r` (`0 < r`) that are normal domains at `p`. -/
def injectivityBall (p : M) : Set (TangentSpace I p) :=
  ⋃ (r : ℝ) (_ : 0 < r) (_ : IsNormalDomain I M p (Metric.ball 0 r)), Metric.ball 0 r

/-- Definitional unfolding of `injectivityBall`. -/
theorem injectivityBall_def (p : M) :
    injectivityBall I M p =
      ⋃ (r : ℝ) (_ : 0 < r) (_ : IsNormalDomain I M p (Metric.ball 0 r)), Metric.ball 0 r := by
  unfold injectivityBall
  rfl

/-- Existential membership characterization for `injectivityBall`. -/
theorem mem_injectivityBall_iff_exists {p : M} {v : TangentSpace I p} :
    v ∈ injectivityBall I M p ↔
      ∃ r : ℝ, 0 < r ∧ IsNormalDomain I M p (Metric.ball 0 r) ∧ v ∈ Metric.ball 0 r := by
  simp only [injectivityBall_def, mem_iUnion, mem_ball_zero_iff, exists_prop]

/-- Two vectors in `injectivityBall I M p` lie in a common normal ball around `0`. -/
private theorem exists_normalBall_mem_pair {p : M} {v w : TangentSpace I p}
    (hv : v ∈ injectivityBall I M p) (hw : w ∈ injectivityBall I M p) :
    ∃ r : ℝ, 0 < r ∧ IsNormalDomain I M p (Metric.ball 0 r) ∧
      v ∈ Metric.ball 0 r ∧ w ∈ Metric.ball 0 r := by
  obtain ⟨r₁, hr₁, h₁, hv₁⟩ := mem_injectivityBall_iff_exists.mp hv
  obtain ⟨r₂, hr₂, h₂, hw₂⟩ := mem_injectivityBall_iff_exists.mp hw
  rcases le_total r₁ r₂ with hle | hle
  · exact ⟨r₂, hr₂, h₂, Metric.ball_subset_ball hle hv₁, hw₂⟩
  · exact ⟨r₁, hr₁, h₁, hv₁, Metric.ball_subset_ball hle hw₂⟩

/-- If `injectivityBall I M p` is nonempty, then it is a normal domain at `p`. -/
private theorem isNormalDomain_injectivityBall_of_nonempty {p : M}
    (hne : (injectivityBall I M p).Nonempty) :
    IsNormalDomain I M p (injectivityBall I M p) := by
  obtain ⟨v₀, hv₀⟩ := hne
  obtain ⟨r₀, hr₀, hr₀norm, _⟩ := mem_injectivityBall_iff_exists.mp hv₀
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball
  · exact mem_injectivityBall_iff_exists.mpr ⟨r₀, hr₀, hr₀norm, Metric.mem_ball_self hr₀⟩
  · refine starConvex_iUnion fun r ↦ starConvex_iUnion fun hr ↦ starConvex_iUnion fun _ ↦ ?_
    exact (convex_ball (0 : TangentSpace I p) r).starConvex (Metric.mem_ball_self hr)
  · intro v hv
    obtain ⟨r, _, hrnorm, hvr⟩ := mem_injectivityBall_iff_exists.mp hv
    exact hrnorm.subset_expDomain hvr
  · intro v hv w hw hvw
    obtain ⟨r, _, hrnorm, hvr, hwr⟩ := exists_normalBall_mem_pair hv hw
    exact hrnorm.injOn hvr hwr hvw
  · rintro ⟨v, hv⟩
    obtain ⟨r, _, hrnorm, hvr⟩ := mem_injectivityBall_iff_exists.mp hv
    exact hrnorm.isLocalDiffeomorphOn ⟨v, hvr⟩

/-- The injectivity ball `injectivityBall I M p` is a normal domain at `p`. -/
theorem isNormalDomain_injectivityBall [I.Boundaryless] [T2Space M] (p : M) :
    IsNormalDomain I M p (injectivityBall I M p) := by
  obtain ⟨r, hr, hrnorm⟩ := exists_isNormalDomain_ball (I := I) (M := M) p
  exact isNormalDomain_injectivityBall_of_nonempty
    ⟨0, mem_injectivityBall_iff_exists.mpr ⟨r, hr, hrnorm, Metric.mem_ball_self hr⟩⟩

/-- The origin of `T_p M` belongs to `injectivityBall I M p`. -/
theorem zero_mem_injectivityBall [I.Boundaryless] [T2Space M] (p : M) :
    (0 : TangentSpace I p) ∈ injectivityBall I M p :=
  (isNormalDomain_injectivityBall p).zero_mem

/-- The injectivity ball `injectivityBall I M p` is convex. -/
theorem convex_injectivityBall (p : M) : Convex ℝ (injectivityBall I M p) := by
  refine convex_iff_segment_subset.2 fun v hv w hw z hz ↦ ?_
  obtain ⟨r, hr, hrnorm, hvr, hwr⟩ := exists_normalBall_mem_pair hv hw
  exact mem_injectivityBall_iff_exists.mpr
    ⟨r, hr, hrnorm, (convex_ball (0 : TangentSpace I p) r).segment_subset hvr hwr hz⟩

end InjectivityBall

section InjectivityRadiusCharacterization

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Existence of a strictly larger radius `R > r` strictly below
`TauCeti.Manifold.injectivityRadiusAt I M p`. -/
theorem exists_radius_btwn_of_lt {p : M} {r : ℝ} (hr : 0 < r)
    (hlt : ENNReal.ofReal r < injectivityRadiusAt I M p) :
    ∃ R : ℝ, r < R ∧ ENNReal.ofReal R < injectivityRadiusAt I M p := by
  by_cases htop : injectivityRadiusAt I M p = ⊤
  · exact ⟨r + 1, lt_add_one r, htop ▸ ENNReal.ofReal_lt_top⟩
  · have hlt' : r < (injectivityRadiusAt I M p).toReal := by
      have h1 := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top htop).mpr hlt
      rwa [ENNReal.toReal_ofReal hr.le] at h1
    refine ⟨(r + (injectivityRadiusAt I M p).toReal) / 2, by linarith, ?_⟩
    calc ENNReal.ofReal ((r + (injectivityRadiusAt I M p).toReal) / 2)
        < ENNReal.ofReal (injectivityRadiusAt I M p).toReal :=
          (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
      _ = injectivityRadiusAt I M p := ENNReal.ofReal_toReal htop

section BoundarylessRiemannian

variable [I.Boundaryless] [IsRiemannianManifold I M]

/-- Helper bound for `TauCeti.Manifold.injectivityRadiusAt` from a positive normal ball radius. -/
private theorem ofReal_le_injectivityRadiusAt {p : M} {r : ℝ} (hr : 0 < r)
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) :
    ENNReal.ofReal r ≤ injectivityRadiusAt I M p := by
  rw [injectivityRadiusAt_def]
  refine le_iInf fun v ↦ ?_
  have hv : ‖v.val‖ = 1 := mem_sphere_zero_iff_norm.mp v.property
  refine le_of_forall_lt fun c hc ↦ ?_
  have hne : c ≠ ⊤ := ne_top_of_lt hc
  have hct : c.toReal < r := by
    simpa [ENNReal.ofReal_toReal hne] using
      (ENNReal.ofReal_lt_ofReal_iff hr).mp (by rwa [ENNReal.ofReal_toReal hne])
  set t : ℝ := c.toReal / 2 + r / 2
  have ht_pos : 0 < t := by dsimp [t]; linarith [ENNReal.toReal_nonneg (a := c)]
  have htr : t < r := by dsimp [t]; linarith
  have hct' : c < ENNReal.ofReal t := by
    rw [← ENNReal.ofReal_toReal hne]
    exact (ENNReal.ofReal_lt_ofReal_iff ht_pos).mpr (by dsimp [t]; linarith)
  have hmem : t • v.val ∈ Metric.ball (0 : TangentSpace I p) r := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht_pos.le, hv, mul_one]
    exact htr
  have hedist := hU.edist_riemannianExp_eq_of_mem_ball Subset.rfl hmem
  have hdist : dist p (riemannianExp I M p (t • v.val)) = t := by
    rw [dist_edist, hedist, toReal_eNorm, norm_smul, Real.norm_of_nonneg ht_pos.le, hv, mul_one]
  exact hct'.trans_le (le_cutTime_of_dist_eq ht_pos.le hdist)

/-- The pointwise injectivity radius `TauCeti.Manifold.injectivityRadiusAt I M p` is strictly
positive on any boundaryless smooth Riemannian manifold. -/
theorem zero_lt_injectivityRadiusAt (p : M) :
    0 < injectivityRadiusAt I M p := by
  obtain ⟨r, hr, hrnorm⟩ := exists_isNormalDomain_ball (I := I) (M := M) p
  exact (ENNReal.ofReal_pos.mpr hr).trans_le (ofReal_le_injectivityRadiusAt hr hrnorm)

section Complete

variable [CompleteSpace M]

/-- **Normal-ball characterization of `TauCeti.Manifold.injectivityRadiusAt`.** On a complete
boundaryless smooth Riemannian manifold, the cut-time injectivity radius at `p` equals the supremum
of `ENNReal.ofReal r` over all `r > 0` such that `Metric.ball 0 r` is a normal domain at `p`. -/
theorem injectivityRadiusAt_eq_iSup_isNormalDomain_ball (p : M) :
    injectivityRadiusAt I M p =
      ⨆ (r : ℝ) (_ : 0 < r) (_ : IsNormalDomain I M p (Metric.ball 0 r)), ENNReal.ofReal r := by
  refine le_antisymm ?_ (iSup_le fun r ↦ iSup_le fun hr ↦ iSup_le fun hU ↦
    ofReal_le_injectivityRadiusAt hr hU)
  refine le_of_forall_lt fun c hc ↦ ?_
  obtain ⟨r, _, hcr, hrlt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hc
  have hr : 0 < r := ENNReal.ofReal_pos.mp (zero_le.trans_lt hcr)
  have hnorm : IsNormalDomain I M p (Metric.ball 0 r) :=
    isNormalDomain_ball_of_lt_injectivityRadiusAt hr hrlt
  exact hcr.trans_le (le_iSup_of_le r (le_iSup_of_le hr (le_iSup (fun _ ↦ ENNReal.ofReal r) hnorm)))

/-- A tangent vector `v ∈ T_p M` belongs to `injectivityBall I M p` if and only if
`‖v‖ₑ < injectivityRadiusAt I M p`. -/
@[simp]
theorem mem_injectivityBall_iff (p : M) (v : TangentSpace I p) :
    v ∈ injectivityBall I M p ↔ ‖v‖ₑ < injectivityRadiusAt I M p := by
  constructor
  · intro hv
    obtain ⟨r, hr, hrnorm, hvr⟩ := mem_injectivityBall_iff_exists.mp hv
    rw [← ofReal_norm]
    exact ((ENNReal.ofReal_lt_ofReal_iff hr).mpr (mem_ball_zero_iff.mp hvr)).trans_le
      (ofReal_le_injectivityRadiusAt hr hrnorm)
  · intro hlt
    rw [injectivityRadiusAt_eq_iSup_isNormalDomain_ball] at hlt
    obtain ⟨r, hr, hrnorm, hvr⟩ := by simpa only [lt_iSup_iff] using hlt
    rw [← ofReal_norm] at hvr
    exact mem_injectivityBall_iff_exists.mpr
      ⟨r, hr, hrnorm, mem_ball_zero_iff.mpr ((ENNReal.ofReal_lt_ofReal_iff hr).mp hvr)⟩

/-- Real-norm membership characterization for `injectivityBall I M p`. -/
theorem mem_injectivityBall_iff_ofReal (p : M) (v : TangentSpace I p) :
    v ∈ injectivityBall I M p ↔ ENNReal.ofReal ‖v‖ < injectivityRadiusAt I M p := by
  rw [mem_injectivityBall_iff, ofReal_norm]

/-- An open tangent ball `Metric.ball 0 r` is contained in `injectivityBall I M p` if and only if
`ENNReal.ofReal r ≤ injectivityRadiusAt I M p`. -/
theorem ball_subset_injectivityBall_iff (p : M) (r : ℝ) :
    Metric.ball (0 : TangentSpace I p) r ⊆ injectivityBall I M p ↔
      ENNReal.ofReal r ≤ injectivityRadiusAt I M p := by
  rcases le_or_gt r 0 with hr | hr
  · simp [Metric.ball_eq_empty.mpr hr, ENNReal.ofReal_of_nonpos hr]
  · constructor
    · intro hsub
      rcases subsingleton_or_nontrivial (TangentSpace I p) with hsub_sp | hnontriv
      · obtain ⟨r₀, hr₀, hr₀norm, _⟩ :=
          mem_injectivityBall_iff_exists.mp (hsub (Metric.mem_ball_self hr))
        have hball_eq : Metric.ball (0 : TangentSpace I p) r = Metric.ball 0 r₀ := by
          ext w
          simp [Subsingleton.elim w 0, hr, hr₀]
        exact ofReal_le_injectivityRadiusAt hr (hball_eq ▸ hr₀norm)
      · refine le_of_forall_lt fun c hc ↦ ?_
        have hne : c ≠ ⊤ := ne_top_of_lt hc
        have hcr : c.toReal < r := by
          simpa [ENNReal.ofReal_toReal hne] using
            (ENNReal.ofReal_lt_ofReal_iff hr).mp (by rwa [ENNReal.ofReal_toReal hne])
        set s : ℝ := (c.toReal + r) / 2
        have hs₀ : 0 < s := by dsimp [s]; linarith [ENNReal.toReal_nonneg (a := c)]
        have hsr : s < r := by dsimp [s]; linarith
        obtain ⟨w, hw⟩ := exists_norm_eq (TangentSpace I p) hs₀.le
        have hwmem : w ∈ injectivityBall I M p := hsub (mem_ball_zero_iff.mpr (hw ▸ hsr))
        rw [mem_injectivityBall_iff, ← ofReal_norm, hw] at hwmem
        have hcs : c < ENNReal.ofReal s := by
          rw [← ENNReal.ofReal_toReal hne]
          exact (ENNReal.ofReal_lt_ofReal_iff hs₀).mpr (by dsimp [s]; linarith)
        exact hcs.trans hwmem
    · intro hle v hv
      rw [mem_injectivityBall_iff, ← ofReal_norm]
      exact ((ENNReal.ofReal_lt_ofReal_iff hr).mpr (mem_ball_zero_iff.mp hv)).trans_le hle

/-- A closed tangent ball `Metric.closedBall 0 r` with
`ENNReal.ofReal r < injectivityRadiusAt I M p` is contained in `injectivityBall I M p`. -/
theorem closedBall_subset_injectivityBall_of_lt {p : M} {r : ℝ}
    (hlt : ENNReal.ofReal r < injectivityRadiusAt I M p) :
    Metric.closedBall (0 : TangentSpace I p) r ⊆ injectivityBall I M p := by
  intro v hv
  rw [mem_injectivityBall_iff, ← ofReal_norm]
  exact (ENNReal.ofReal_le_ofReal (mem_closedBall_zero_iff.mp hv)).trans_lt hlt

/-- Every positive-radius open tangent ball of radius at most `injectivityRadiusAt I M p` is a
normal domain at `p`. -/
theorem isNormalDomain_ball_of_le {p : M} {r : ℝ} (hr : 0 < r)
    (hle : ENNReal.ofReal r ≤ injectivityRadiusAt I M p) :
    IsNormalDomain I M p (Metric.ball 0 r) := by
  have hsub := (ball_subset_injectivityBall_iff p r).mpr hle
  have hne : (injectivityBall I M p).Nonempty := ⟨0, hsub (Metric.mem_ball_self hr)⟩
  exact (isNormalDomain_injectivityBall_of_nonempty hne).ball hsub hr

/-- An open tangent ball `Metric.ball 0 r` is a normal domain at `p` if and only if `0 < r` and
`ENNReal.ofReal r ≤ injectivityRadiusAt I M p`. -/
theorem isNormalDomain_ball_iff (p : M) (r : ℝ) :
    IsNormalDomain I M p (Metric.ball 0 r) ↔
      0 < r ∧ ENNReal.ofReal r ≤ injectivityRadiusAt I M p := by
  constructor
  · intro h
    have hr : 0 < r := by simpa using h.zero_mem
    exact ⟨hr, ofReal_le_injectivityRadiusAt hr h⟩
  · rintro ⟨hr, hle⟩
    exact isNormalDomain_ball_of_le hr hle

/-- The exponential image of a closed tangent ball of radius strictly less than
`injectivityRadiusAt I M p` is compact. -/
theorem isCompact_riemannianExp_image_closedBall_of_lt
    {p : M} {r : ℝ} (hlt : ENNReal.ofReal r < injectivityRadiusAt I M p) :
    IsCompact (riemannianExp I M p '' Metric.closedBall 0 r) :=
  isCompact_riemannianExp_image_closedBall p
    ((closedBall_subset_injectivityBall_of_lt hlt).trans
      (isNormalDomain_injectivityBall p).subset_expDomain)

/-- The exponential map at `p` maps `injectivityBall I M p` onto
`Metric.eball p (injectivityRadiusAt I M p)`. -/
theorem image_injectivityBall (p : M) :
    riemannianExp I M p '' injectivityBall I M p = Metric.eball p (injectivityRadiusAt I M p) := by
  ext q
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨r, _, hrnorm, hvr⟩ := mem_injectivityBall_iff_exists.mp hv
    rw [mem_eball', hrnorm.edist_riemannianExp_eq_of_mem_ball Subset.rfl hvr]
    exact (mem_injectivityBall_iff p v).mp hv
  · intro hq
    rw [mem_eball', injectivityRadiusAt_eq_iSup_isNormalDomain_ball] at hq
    obtain ⟨r, hr, hrnorm, hqr⟩ := by simpa only [lt_iSup_iff] using hq
    have hqball : q ∈ riemannianExp I M p '' Metric.ball 0 r := by
      rw [hrnorm.image_riemannianExp_ball Subset.rfl, mem_eball']
      exact hqr
    exact image_mono ((ball_subset_injectivityBall_iff p r).mpr
      (ofReal_le_injectivityRadiusAt hr hrnorm)) hqball

/-- For `ENNReal.ofReal r ≤ injectivityRadiusAt I M p`, the exponential map at `p` maps
`Metric.ball 0 r` onto `Metric.eball p (ENNReal.ofReal r)`. -/
theorem image_riemannianExp_ball_of_le {p : M} {r : ℝ}
    (hle : ENNReal.ofReal r ≤ injectivityRadiusAt I M p) :
    riemannianExp I M p '' Metric.ball 0 r = Metric.eball p (ENNReal.ofReal r) :=
  (isNormalDomain_injectivityBall p).image_riemannianExp_ball
    ((ball_subset_injectivityBall_iff p r).mpr hle)

end Complete

end BoundarylessRiemannian

end InjectivityRadiusCharacterization

section CanonicalBallLog

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I M) in
/-- The **canonical Riemannian ball logarithm** at `p`: the Riemannian logarithm relative to
`injectivityBall I M p`. On `Metric.eball p (injectivityRadiusAt I M p)`, it smoothly inverts
`riemannianExp I M p`. -/
def riemannianBallLog (p : M) : M → TangentSpace I p :=
  riemannianLog I M p (injectivityBall I M p)

/-- Definitional unfolding of `riemannianBallLog`. -/
theorem riemannianBallLog_def (p : M) :
    riemannianBallLog I M p = riemannianLog I M p (injectivityBall I M p) := by
  unfold riemannianBallLog
  rfl

/-- The canonical ball logarithm inverts `riemannianExp I M p` on `injectivityBall I M p`. -/
@[simp]
theorem riemannianBallLog_riemannianExp [I.Boundaryless] [T2Space M]
    {p : M} {v : TangentSpace I p} (hv : v ∈ injectivityBall I M p) :
    riemannianBallLog I M p (riemannianExp I M p v) = v := by
  rw [riemannianBallLog_def]
  exact (isNormalDomain_injectivityBall p).riemannianLog_riemannianExp hv

/-- The canonical ball logarithm vanishes at the base point `p`. -/
@[simp]
theorem riemannianBallLog_self [I.Boundaryless] [T2Space M] (p : M) :
    riemannianBallLog I M p p = 0 := by
  rw [riemannianBallLog_def]
  exact (isNormalDomain_injectivityBall p).riemannianLog_self

/-- On the exponential image of any subset `U ⊆ injectivityBall I M p`, the canonical ball
logarithm agrees with `riemannianLog I M p U`. -/
theorem riemannianBallLog_eq_riemannianLog [I.Boundaryless] [T2Space M]
    {p : M} {U : Set (TangentSpace I p)} (hsub : U ⊆ injectivityBall I M p)
    {q : M} (hq : q ∈ riemannianExp I M p '' U) :
    riemannianBallLog I M p q = riemannianLog I M p U q := by
  have hmem : riemannianLog I M p U q ∈ injectivityBall I M p := hsub (riemannianLog_mem hq)
  calc riemannianBallLog I M p q
      = riemannianBallLog I M p (riemannianExp I M p (riemannianLog I M p U q)) := by
        rw [riemannianExp_riemannianLog hq]
    _ = riemannianLog I M p U q := riemannianBallLog_riemannianExp hmem

end CanonicalBallLog

section MetricBallLog

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [I.Boundaryless]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

/-- For `q ∈ Metric.eball p (injectivityRadiusAt I M p)`, `riemannianBallLog I M p q` lies in
`injectivityBall I M p`. -/
theorem riemannianBallLog_mem {p q : M}
    (hq : q ∈ Metric.eball p (injectivityRadiusAt I M p)) :
    riemannianBallLog I M p q ∈ injectivityBall I M p := by
  rw [riemannianBallLog_def]
  exact riemannianLog_mem ((image_injectivityBall (I := I) p).symm ▸ hq)

/-- For `q ∈ Metric.eball p (injectivityRadiusAt I M p)`,
`‖riemannianBallLog I M p q‖ₑ < injectivityRadiusAt I M p`. -/
theorem enorm_riemannianBallLog_lt {p q : M}
    (hq : q ∈ Metric.eball p (injectivityRadiusAt I M p)) :
    ‖riemannianBallLog I M p q‖ₑ < injectivityRadiusAt I M p :=
  (mem_injectivityBall_iff p _).mp (riemannianBallLog_mem hq)

/-- The exponential map inverts `riemannianBallLog I M p` on
`Metric.eball p (injectivityRadiusAt I M p)`. -/
@[simp]
theorem riemannianExp_riemannianBallLog {p q : M}
    (hq : q ∈ Metric.eball p (injectivityRadiusAt I M p)) :
    riemannianExp I M p (riemannianBallLog I M p q) = q := by
  rw [riemannianBallLog_def]
  exact riemannianExp_riemannianLog ((image_injectivityBall (I := I) p).symm ▸ hq)

/-- On `Metric.eball p (injectivityRadiusAt I M p)`, the extended distance from `p` equals the
extended norm of `riemannianBallLog I M p q`. -/
theorem edist_eq_enorm_riemannianBallLog {p q : M}
    (hq : q ∈ Metric.eball p (injectivityRadiusAt I M p)) :
    edist p q = ‖riemannianBallLog I M p q‖ₑ := by
  obtain ⟨r, _, hrnorm, hvr⟩ := mem_injectivityBall_iff_exists.mp (riemannianBallLog_mem hq)
  calc edist p q
      = edist p (riemannianExp I M p (riemannianBallLog I M p q)) := by
        rw [riemannianExp_riemannianBallLog hq]
    _ = ‖riemannianBallLog I M p q‖ₑ :=
        hrnorm.edist_riemannianExp_eq_of_mem_ball Subset.rfl hvr

/-- The canonical ball logarithm is smooth on `Metric.eball p (injectivityRadiusAt I M p)`. -/
theorem contMDiffOn_riemannianBallLog (p : M) :
    ContMDiffOn I 𝓘(ℝ, TangentSpace I p) ∞ (riemannianBallLog I M p)
      (Metric.eball p (injectivityRadiusAt I M p)) := by
  rw [riemannianBallLog_def, ← image_injectivityBall (I := I)]
  exact (isNormalDomain_injectivityBall p).contMDiffOn_riemannianLog

/-- The canonical ball logarithm is continuous on `Metric.eball p (injectivityRadiusAt I M p)`. -/
theorem continuousOn_riemannianBallLog (p : M) :
    ContinuousOn (riemannianBallLog I M p) (Metric.eball p (injectivityRadiusAt I M p)) :=
  (contMDiffOn_riemannianBallLog p).continuousOn

/-- On `Metric.eball p (injectivityRadiusAt I M p)`, the Riemannian distance from `p` equals the
norm of `riemannianBallLog I M p q`. -/
theorem dist_eq_norm_riemannianBallLog {p q : M}
    (hq : q ∈ Metric.eball p (injectivityRadiusAt I M p)) :
    dist p q = ‖riemannianBallLog I M p q‖ := by
  rw [dist_edist, edist_eq_enorm_riemannianBallLog hq, toReal_eNorm]

end MetricBallLog

section FirstVariationAndKarcher

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [I.Boundaryless]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

/-- **Pointwise first variation of geodesic energy in a normal ball.** For
`x ∈ Metric.eball μ (injectivityRadiusAt I M μ)` and `v : TangentSpace I μ`, the energy of the
variation `s ↦ exp_μ ((1 - s) • (t • v) + s • log_μ x)` on `[0, 1]` has derivative
`-⟪v, log_μ x⟫` at `t = 0`. -/
theorem hasDerivAt_energy_riemannianBallLog
    {μ x : M} (hx : x ∈ Metric.eball μ (injectivityRadiusAt I M μ))
    (v : TangentSpace I μ) :
    HasDerivAt
      (fun t : ℝ ↦ energy I (fun s : ℝ ↦
        riemannianExp I M μ ((1 - s) • (t • v) + s • riemannianBallLog I M μ x)) 0 1)
      (-inner ℝ v (riemannianBallLog I M μ x)) 0 := by
  set w : TangentSpace I μ := riemannianBallLog I M μ x
  have hw : w ∈ injectivityBall I M μ := riemannianBallLog_mem hx
  let F : ℝ → ℝ → M := fun t s ↦ riemannianExp I M μ ((1 - s) • (t • v) + s • w)
  let φ : ℝ × ℝ → TangentSpace I μ := fun z ↦ (1 - z.2) • (z.1 • v) + z.2 • w
  have hφ : ContDiff ℝ ∞ φ :=
    ((contDiff_const.sub contDiff_snd).smul (contDiff_fst.smul contDiff_const)).add
      (contDiff_snd.smul contDiff_const)
  have hF : ∀ s ∈ uIcc (0 : ℝ) 1,
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, s) := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    have hmem : φ (0, s) ∈ expDomain I M μ := by
      have hconv : (1 - s) • (0 : TangentSpace I μ) + s • w ∈ injectivityBall I M μ :=
        (convex_injectivityBall μ) (zero_mem_injectivityBall μ) hw
          (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
      have hφeq : φ (0, s) = (1 - s) • (0 : TangentSpace I μ) + s • w := by
        simp [φ]
      rw [hφeq]
      exact (isNormalDomain_injectivityBall μ).subset_expDomain hconv
    exact ((contMDiffAt_riemannianExp hmem).comp (0, s) hφ.contMDiff.contMDiffAt).of_le
      (by simp)
  have hderiv := hasDerivAt_energy hF
  have hV1 : variationField I F 1 = 0 := by
    refine variationField_eq_zero (Eventually.of_forall fun t ↦ ?_)
    simp [F]
  have hF00 : F 0 0 = μ := by simp [F]
  have hinner0 : inner ℝ (variationField I F 0) (curveVelocity I (F 0) 0) = inner ℝ v w := by
    have h1 : variationField I F 0 = v := by
      have hcurve : (fun t ↦ F t 0) = fun t ↦ riemannianExp I M μ (t • v) :=
        funext fun t ↦ by simp [F]
      rw [variationField_apply, hcurve]
      exact curveVelocity_riemannianExp_smul_zero μ v
    have h2 : curveVelocity I (F 0) 0 = w := by
      have hF0 : F 0 = fun s ↦ riemannianExp I M μ (s • w) := funext fun s ↦ by simp [F]
      rw [hF0]
      exact curveVelocity_riemannianExp_smul_zero μ w
    calc inner ℝ (variationField I F 0) (curveVelocity I (F 0) 0)
        = @inner ℝ (TangentSpace I (F 0 0)) _ v w := by rw [h1, h2]
      _ = inner ℝ v w := congrArg (fun p : M ↦ @inner ℝ (TangentSpace I p) _ v w) hF00
  have hint : ∫ s in (0 : ℝ)..1, inner ℝ (variationField I F s)
      (acceleration (leviCivitaConnection I M) (F 0) s) = 0 := by
    have hF0 : F 0 = maximalGeodesic I M μ w :=
      funext fun s ↦ by simp [F, riemannianExp_smul]
    refine (intervalIntegral.integral_congr_uIoo (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_).trans
      intervalIntegral.integral_zero
    rw [uIoo_of_le zero_le_one] at hs
    have hsgeo : s ∈ geodesicInterval I M μ w :=
      (isNormalDomain_injectivityBall μ).mem_geodesicInterval hw hs.1.le hs.2.le
    have hacc : acceleration (leviCivitaConnection I M) (F 0) s = 0 := by
      rw [hF0]
      exact acceleration_maximalGeodesic_eq_zero hsgeo
    rw [hacc, inner_zero_right]
  refine hderiv.congr_deriv ?_
  rw [hV1, inner_zero_left, hinner0, hint]
  ring

/-- Helper: continuity on `Metric.ball 0 r` of `(∫ s in 0..1, h (w, t, s)) / 2` when `h` is
continuous and uniformly bounded on `Metric.ball 0 r ×ˢ {t} ×ˢ Icc 0 1`. -/
private lemma continuousOn_half_intervalIntegral_ball
    {W : Type*} [NormedAddCommGroup W]
    {r t B : ℝ} {h : W × ℝ × ℝ → ℝ} {U : Set (W × ℝ × ℝ)}
    (hh : ContinuousOn h U)
    (hsub : ∀ w ∈ Metric.ball (0 : W) r, ∀ s ∈ Icc (0 : ℝ) 1,
      (w, t, s) ∈ U ∧ ‖h (w, t, s)‖ ≤ B) :
    ContinuousOn (fun w : W ↦ (∫ s in (0 : ℝ)..1, h (w, t, s)) / 2)
      (Metric.ball 0 r) := by
  have huIoc : uIoc (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 :=
    uIoc_subset_uIcc.trans (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).subset
  rw [continuousOn_iff_continuous_domRestrict]
  refine Continuous.div_const ?_ 2
  refine intervalIntegral.continuous_of_dominated_interval (bound := fun _ : ℝ ↦ B)
    (fun w ↦ ?_) (fun w ↦ ?_) intervalIntegrable_const ?_
  · have hcont : ContinuousOn (fun s : ℝ ↦ h (w.val, t, s)) (Icc 0 1) :=
      hh.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
        fun s hs ↦ (hsub w.val w.property s hs).1
    exact (hcont.mono huIoc).aestronglyMeasurable measurableSet_uIoc
  · exact Eventually.of_forall fun s hs ↦ (hsub w.val w.property s (huIoc hs)).2
  · refine Eventually.of_forall fun s hs ↦ ?_
    have hcont : ContinuousOn (fun w' : W ↦ h (w', t, s)) (Metric.ball 0 r) :=
      hh.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const)).continuousOn
        fun w' hw' ↦ (hsub w' hw' s (huIoc hs)).1
    exact continuousOn_iff_continuous_domRestrict.mp hcont

/-- Helper: differentiation of `t' ↦ (∫ s in 0..1, g (w, t', s)) / 2` on an open product set. -/
private theorem hasDerivAt_half_intervalIntegral_prod
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g gt : W × ℝ × ℝ → ℝ} {U : Set (W × ℝ × ℝ)} (hUo : IsOpen U) (hg : ContDiffOn ℝ 1 g U)
    (hgt : ∀ p ∈ U, gt p = fderiv ℝ g p (0, 1, 0))
    {w : W} {t : ℝ} (hsub : ∀ s ∈ Icc (0 : ℝ) 1, (w, t, s) ∈ U) :
    HasDerivAt (fun t' : ℝ ↦ (∫ s in (0 : ℝ)..1, g (w, t', s)) / 2)
      ((∫ s in (0 : ℝ)..1, gt (w, t, s)) / 2) t := by
  have huIcc : uIcc (0 : ℝ) 1 = Icc (0 : ℝ) 1 := uIcc_of_le zero_le_one
  let G : ℝ × ℝ → ℝ := fun z ↦ g (w, z.1, z.2)
  let V : Set (ℝ × ℝ) := (fun z : ℝ × ℝ ↦ (w, z.1, z.2)) ⁻¹' U
  have hVo : IsOpen V :=
    hUo.preimage (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))
  have hG : ContDiffOn ℝ 1 G V :=
    hg.comp (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd)).contDiffOn
      fun _ hz ↦ hz
  have hsubV : {t} ×ˢ uIcc (0 : ℝ) 1 ⊆ V := by
    rintro ⟨t', s⟩ ⟨ht', hs⟩
    change t' = t at ht'
    rw [huIcc] at hs
    rw [ht']
    exact hsub s hs
  have hderivG := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn hVo hG hsubV).2
  have hderiv_eq : ∫ s in (0 : ℝ)..1, fderiv ℝ G (t, s) (1, 0) =
      ∫ s in (0 : ℝ)..1, gt (w, t, s) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [huIcc] at hs
    have hmemU : (w, t, s) ∈ U := hsub s hs
    have hmemV : (t, s) ∈ V := hmemU
    have hdg : HasFDerivAt g (fderiv ℝ g (w, t, s)) (w, t, s) :=
      ((hg.differentiableOn one_ne_zero _ hmemU).differentiableAt
        (hUo.mem_nhds hmemU)).hasFDerivAt
    have hdG : HasFDerivAt G (fderiv ℝ G (t, s)) (t, s) :=
      ((hG.differentiableOn one_ne_zero _ hmemV).differentiableAt
        (hVo.mem_nhds hmemV)).hasFDerivAt
    have hts : HasDerivAt (fun t' : ℝ ↦ (t', s)) (1, 0) t :=
      (hasDerivAt_id' t).prodMk (hasDerivAt_const t s)
    have hwts : HasDerivAt (fun t' : ℝ ↦ (w, t', s)) (0, 1, 0) t :=
      (hasDerivAt_const t w).prodMk hts
    have h1 : HasDerivAt (fun t' : ℝ ↦ g (w, t', s)) (gt (w, t, s)) t := by
      rw [hgt _ hmemU]
      exact HasFDerivAt.comp_hasDerivAt (f := fun t' : ℝ ↦ (w, t', s)) t hdg hwts
    have h2 : HasDerivAt (fun t' : ℝ ↦ G (t', s)) (fderiv ℝ G (t, s) (1, 0)) t :=
      HasFDerivAt.comp_hasDerivAt (f := fun t' : ℝ ↦ (t', s)) t hdG hts
    exact h2.unique h1
  rw [hderiv_eq] at hderivG
  exact hderivG.div_const 2

/-- **Uniform derivative bound for normal-ball geodesic energy variations.** For `0 < r` with
`ENNReal.ofReal r < injectivityRadiusAt I M μ` and any `v : TangentSpace I μ`, on a uniform
interval `Metric.ball 0 δ` around `0`:
1. every segment from `t • v` to `riemannianBallLog I M μ x` for
   `x ∈ Metric.eball μ (ENNReal.ofReal r)` lies in `expDomain I M μ`;
2. `x ↦ energy I (fun s ↦ exp_μ ((1 - s) • (t • v) + s • log_μ x)) 0 1` is continuous and
   uniformly bounded on `Metric.eball μ (ENNReal.ofReal r)`;
3. there exists `g' : M → ℝ → ℝ` continuous in `x` on `Metric.eball μ (ENNReal.ofReal r)` such
   that `t' ↦ energy I (fun s ↦ exp_μ ((1 - s) • (t' • v) + s • log_μ x)) 0 1` has derivative
   `g' x t` with `‖g' x t‖ ≤ C` for all `x ∈ Metric.eball μ (ENNReal.ofReal r)` and
   `t ∈ Metric.ball 0 δ`, and `g' x 0 = -inner ℝ v (riemannianBallLog I M μ x)`. -/
theorem exists_uniform_hasDerivAt_energy_riemannianBallLog
    {μ : M} {r : ℝ} (hr : 0 < r) (hlt : ENNReal.ofReal r < injectivityRadiusAt I M μ)
    (v : TangentSpace I μ) :
    ∃ δ > 0, ∃ M₀ C : ℝ, 0 ≤ M₀ ∧ 0 ≤ C ∧
      (∀ t ∈ Metric.ball (0 : ℝ) δ, ∀ x ∈ Metric.eball μ (ENNReal.ofReal r),
        segment ℝ (t • v) (riemannianBallLog I M μ x) ⊆ expDomain I M μ) ∧
      (∀ t ∈ Metric.ball (0 : ℝ) δ,
        ContinuousOn (fun x : M ↦ energy I (fun s : ℝ ↦
          riemannianExp I M μ ((1 - s) • (t • v) + s • riemannianBallLog I M μ x)) 0 1)
          (Metric.eball μ (ENNReal.ofReal r)) ∧
        ∀ x ∈ Metric.eball μ (ENNReal.ofReal r),
          ‖energy I (fun s : ℝ ↦
            riemannianExp I M μ ((1 - s) • (t • v) + s • riemannianBallLog I M μ x)) 0 1‖ ≤ M₀) ∧
      ∃ g' : M → ℝ → ℝ,
        (∀ t ∈ Metric.ball (0 : ℝ) δ, ContinuousOn (fun x ↦ g' x t)
          (Metric.eball μ (ENNReal.ofReal r))) ∧
        (∀ x ∈ Metric.eball μ (ENNReal.ofReal r), ∀ t ∈ Metric.ball (0 : ℝ) δ,
          HasDerivAt (fun t' : ℝ ↦ energy I (fun s : ℝ ↦
            riemannianExp I M μ ((1 - s) • (t' • v) + s • riemannianBallLog I M μ x)) 0 1)
            (g' x t) t ∧ ‖g' x t‖ ≤ C) ∧
        (∀ x ∈ Metric.eball μ (ENNReal.ofReal r),
          g' x 0 = -inner ℝ v (riemannianBallLog I M μ x)) := by
  have huIcc : uIcc (0 : ℝ) 1 = Icc (0 : ℝ) 1 := uIcc_of_le zero_le_one
  have huIoc : uIoc (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 := uIoc_subset_uIcc.trans huIcc.subset
  obtain ⟨R, hrR, hRlt⟩ := exists_radius_btwn_of_lt hr hlt
  set δ : ℝ := (R - r) / (‖v‖ + 1)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hrR) (by positivity)
  let Fprod := TangentSpace I μ × ℝ × ℝ
  let lin : Fprod → TangentSpace I μ := fun p ↦ (1 - p.2.2) • (p.2.1 • v) + p.2.2 • p.1
  have hlin : ContDiff ℝ ∞ lin :=
    ((contDiff_const.sub contDiff_snd.snd).smul (contDiff_snd.fst.smul contDiff_const)).add
      (contDiff_snd.snd.smul contDiff_fst)
  let U : Set Fprod := lin ⁻¹' expDomain I M μ
  have hUo : IsOpen U := (isOpen_expDomain μ).preimage hlin.continuous
  let f : Fprod → M := fun p ↦ riemannianExp I M μ (lin p)
  have hf : ContMDiffOn 𝓘(ℝ, Fprod) I ∞ f U :=
    (contMDiffOn_riemannianExp μ).comp hlin.contMDiff.contMDiffOn fun _ hp ↦ hp
  let g : Fprod → ℝ := fun p ↦
    inner ℝ (mfderiv 𝓘(ℝ, Fprod) I f p (0, 0, 1)) (mfderiv 𝓘(ℝ, Fprod) I f p (0, 0, 1))
  have hg : ContDiffOn ℝ 1 g U :=
    hf.contDiffOn_inner_mfderiv (m := 1) (by simp) hUo (0, 0, 1) (0, 0, 1)
  let gt : Fprod → ℝ := fun p ↦ fderiv ℝ g p (0, 1, 0)
  have hgt : ContinuousOn gt U :=
    (hg.continuousOn_fderiv_of_isOpen hUo le_rfl).clm_apply continuousOn_const
  let K : Set Fprod := Metric.closedBall 0 r ×ˢ (Metric.closedBall 0 δ ×ˢ Icc 0 1)
  have hK : IsCompact K :=
    (isCompact_closedBall 0 r).prod ((isCompact_closedBall 0 δ).prod isCompact_Icc)
  have hKU : K ⊆ U := by
    rintro ⟨w, t, s⟩ ⟨hw, ht, hs⟩
    rw [mem_closedBall_zero_iff] at hw ht
    dsimp only at hw ht hs
    have hts : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
    have htabs : |t| ≤ δ := Real.norm_eq_abs t ▸ ht
    have hnorm : ‖lin ⟨w, t, s⟩‖ < R := by
      calc ‖(1 - s) • (t • v) + s • w‖
          ≤ ‖(1 - s) • (t • v)‖ + ‖s • w‖ := norm_add_le _ _
        _ = (1 - s) * (|t| * ‖v‖) + s * ‖w‖ := by
            rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg hts,
              Real.norm_of_nonneg hs.1, Real.norm_eq_abs]
        _ ≤ (1 - s) * (δ * ‖v‖) + s * r :=
            add_le_add (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right htabs (norm_nonneg v)) hts)
              (mul_le_mul_of_nonneg_left hw hs.1)
        _ < R := by
            have hdv : δ * ‖v‖ < R - r := by
              rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < ‖v‖ + 1)]
              nlinarith [sub_pos.mpr hrR]
            rcases eq_or_lt_of_le hs.2 with rfl | hs1
            · linarith
            · have h1 : (1 - s) * (δ * ‖v‖) < (1 - s) * (R - r) :=
                mul_lt_mul_of_pos_left hdv (sub_pos.mpr hs1)
              have h2 : s * r ≤ s * R := mul_le_mul_of_nonneg_left hrR.le hs.1
              have h3 : (1 - s) * (R - r) + s * R = R - (1 - s) * r := by ring
              have h4 : 0 ≤ (1 - s) * r := mul_nonneg hts hr.le
              linarith
    exact (isNormalDomain_injectivityBall μ).subset_expDomain
      ((ball_subset_injectivityBall_iff μ R).mpr hRlt.le (mem_ball_zero_iff.mpr hnorm))
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn (hg.continuousOn.mono hKU)
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn (hgt.mono hKU)
  set M₀ : ℝ := max (M₁ / 2) 0
  set C : ℝ := max (C₁ / 2) 0
  have hg_eq : ∀ p ∈ U, g p = ‖curveVelocity I (fun s ↦ f (p.1, p.2.1, s)) p.2.2‖ ^ 2 := by
    rintro ⟨w, t, s⟩ hp
    have hfdiff : MDifferentiableAt 𝓘(ℝ, Fprod) I f (w, t, s) :=
      (hf.contMDiffAt (hUo.mem_nhds hp)).mdifferentiableAt (by simp)
    have hts : HasDerivAt (fun s' : ℝ ↦ (t, s')) (0, 1) s :=
      (hasDerivAt_const s t).prodMk (hasDerivAt_id s)
    have hc : HasDerivAt (fun s' : ℝ ↦ (w, t, s')) (0, 0, 1) s :=
      (hasDerivAt_const s w).prodMk hts
    have hvel : mfderiv 𝓘(ℝ, Fprod) I f (w, t, s) (0, 0, 1) =
        curveVelocity I (fun s' ↦ f (w, t, s')) s :=
      (hfdiff.curveVelocity_comp_mfderiv hc).symm
    dsimp only [g]
    rw [hvel, real_inner_self_eq_norm_sq]
  have hlog_ball : ∀ x ∈ Metric.eball μ (ENNReal.ofReal r),
      riemannianBallLog I M μ x ∈ Metric.ball (0 : TangentSpace I μ) r := by
    intro x hx
    have hx' : x ∈ Metric.eball μ (injectivityRadiusAt I M μ) :=
      Metric.eball_subset_eball hlt.le hx
    rw [mem_eball', edist_eq_enorm_riemannianBallLog hx', ← ofReal_norm] at hx
    exact mem_ball_zero_iff.mpr ((ENNReal.ofReal_lt_ofReal_iff hr).mp hx)
  have hlog_cont : ContinuousOn (riemannianBallLog I M μ) (Metric.eball μ (ENNReal.ofReal r)) :=
    (continuousOn_riemannianBallLog μ).mono (Metric.eball_subset_eball hlt.le)
  let g' : M → ℝ → ℝ := fun x t ↦ (∫ s in (0 : ℝ)..1, gt (riemannianBallLog I M μ x, t, s)) / 2
  have hderiv_g' : ∀ x ∈ Metric.eball μ (ENNReal.ofReal r), ∀ t ∈ Metric.ball (0 : ℝ) δ,
      HasDerivAt (fun t' : ℝ ↦ energy I (fun s : ℝ ↦
        riemannianExp I M μ ((1 - s) • (t' • v) + s • riemannianBallLog I M μ x)) 0 1)
        (g' x t) t ∧ ‖g' x t‖ ≤ C := by
    intro x hx t ht
    set w : TangentSpace I μ := riemannianBallLog I M μ x
    have hw : w ∈ Metric.ball 0 r := hlog_ball x hx
    have hsub_w : ∀ t' ∈ Metric.ball (0 : ℝ) δ, ∀ s ∈ Icc (0 : ℝ) 1, (w, t', s) ∈ U :=
      fun t' ht' s hs ↦ hKU ⟨(Metric.ball_subset_closedBall hw : w ∈ Metric.closedBall 0 r),
        (Metric.ball_subset_closedBall ht' : t' ∈ Metric.closedBall 0 δ), hs⟩
    have hderivG := hasDerivAt_half_intervalIntegral_prod hUo hg (fun _ _ ↦ rfl) (hsub_w t ht)
    have hnear : (fun t' : ℝ ↦ energy I (fun s ↦ f (w, t', s)) 0 1) =ᶠ[𝓝 t]
        fun t' : ℝ ↦ (∫ s in (0 : ℝ)..1, g (w, t', s)) / 2 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds ht] with t' ht'
      rw [energy_def]
      congr 1
      refine (intervalIntegral.integral_congr fun s hs ↦ ?_).symm
      rw [huIcc] at hs
      exact hg_eq _ (hsub_w t' ht' s hs)
    refine ⟨hderivG.congr_of_eventuallyEq hnear, ?_⟩
    have hnorm : ‖∫ s in (0 : ℝ)..1, gt (w, t, s)‖ ≤ C₁ * |1 - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦
        hC₁ _ ⟨(Metric.ball_subset_closedBall hw : w ∈ Metric.closedBall 0 r),
          (Metric.ball_subset_closedBall ht : t ∈ Metric.closedBall 0 δ), huIoc hs⟩
    change ‖(∫ s in (0 : ℝ)..1, gt (w, t, s)) / 2‖ ≤ C
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hnorm
    exact (div_le_div_of_nonneg_right hnorm two_pos.le).trans (le_max_left _ _)
  refine ⟨δ, hδ, M₀, C, le_max_right _ _, le_max_right _ _, ?_, ?_, g', ?_, hderiv_g', ?_⟩
  · intro t ht x hx z hz
    rw [segment_eq_image] at hz
    obtain ⟨s, hs, rfl⟩ := hz
    have hp : (riemannianBallLog I M μ x, t, s) ∈ K :=
      ⟨Metric.ball_subset_closedBall (hlog_ball x hx), Metric.ball_subset_closedBall ht, hs⟩
    exact hKU hp
  · intro t ht
    have hmemK : ∀ w ∈ Metric.ball (0 : TangentSpace I μ) r, ∀ s ∈ Icc (0 : ℝ) 1,
        (w, t, s) ∈ K := fun w hw s hs ↦
      ⟨Metric.ball_subset_closedBall hw, Metric.ball_subset_closedBall ht, hs⟩
    have hsub_g : ∀ w ∈ Metric.ball (0 : TangentSpace I μ) r, ∀ s ∈ Icc (0 : ℝ) 1,
        (w, t, s) ∈ U ∧ ‖g (w, t, s)‖ ≤ M₁ := fun w hw s hs ↦
      ⟨hKU (hmemK w hw s hs), hM₁ _ (hmemK w hw s hs)⟩
    have hcont_w := continuousOn_half_intervalIntegral_ball hg.continuousOn hsub_g
    have heq_w : EqOn (fun w ↦ energy I (fun s ↦ f (w, t, s)) 0 1)
        (fun w ↦ (∫ s in (0 : ℝ)..1, g (w, t, s)) / 2) (Metric.ball 0 r) := by
      intro w hw
      dsimp only
      rw [energy_def]
      congr 1
      refine (intervalIntegral.integral_congr fun s hs ↦ ?_).symm
      rw [huIcc] at hs
      exact hg_eq _ (hsub_g w hw s hs).1
    refine ⟨(hcont_w.congr heq_w).comp hlog_cont hlog_ball, fun x hx ↦ ?_⟩
    have hw := hlog_ball x hx
    have hxw : energy I (fun s ↦ f (riemannianBallLog I M μ x, t, s)) 0 1 =
        (∫ s in (0 : ℝ)..1, g (riemannianBallLog I M μ x, t, s)) / 2 := heq_w hw
    change ‖energy I (fun s ↦ f (riemannianBallLog I M μ x, t, s)) 0 1‖ ≤ M₀
    rw [hxw]
    have hnorm : ‖∫ s in (0 : ℝ)..1, g (riemannianBallLog I M μ x, t, s)‖ ≤ M₁ * |1 - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦
        (hsub_g _ hw s (huIoc hs)).2
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hnorm
    exact (div_le_div_of_nonneg_right hnorm two_pos.le).trans (le_max_left _ _)
  · intro t ht
    have hmemK : ∀ w ∈ Metric.ball (0 : TangentSpace I μ) r, ∀ s ∈ Icc (0 : ℝ) 1,
        (w, t, s) ∈ K := fun w hw s hs ↦
      ⟨Metric.ball_subset_closedBall hw, Metric.ball_subset_closedBall ht, hs⟩
    have hsub_gt : ∀ w ∈ Metric.ball (0 : TangentSpace I μ) r, ∀ s ∈ Icc (0 : ℝ) 1,
        (w, t, s) ∈ U ∧ ‖gt (w, t, s)‖ ≤ C₁ := fun w hw s hs ↦
      ⟨hKU (hmemK w hw s hs), hC₁ _ (hmemK w hw s hs)⟩
    exact (continuousOn_half_intervalIntegral_ball hgt hsub_gt).comp hlog_cont hlog_ball
  · intro x hx
    have hx' : x ∈ Metric.eball μ (injectivityRadiusAt I M μ) :=
      Metric.eball_subset_eball hlt.le hx
    exact (hderiv_g' x hx 0 (Metric.mem_ball_self hδ)).1.unique
      (hasDerivAt_energy_riemannianBallLog hx' v)

/-- **Quadratic energy upper bound for geodesic variations in a normal ball.** For
`x ∈ Metric.eball μ (injectivityRadiusAt I M μ)`, `v : TangentSpace I μ`, and `t : ℝ`, if the
segment from `t • v` to `riemannianBallLog I M μ x` lies in `expDomain I M μ`, then
`dist (riemannianExp I M μ (t • v)) x ^ 2` is at most twice the energy of
`s ↦ exp_μ ((1 - s) • (t • v) + s • log_μ x)` on `[0, 1]`. -/
theorem dist_riemannianExp_sq_le_energy
    {μ x : M} (hx : x ∈ Metric.eball μ (injectivityRadiusAt I M μ))
    (v : TangentSpace I μ) {t : ℝ}
    (hseg : segment ℝ (t • v) (riemannianBallLog I M μ x) ⊆ expDomain I M μ) :
    dist (riemannianExp I M μ (t • v)) x ^ 2 ≤
      2 * energy I (fun s : ℝ ↦
        riemannianExp I M μ ((1 - s) • (t • v) + s • riemannianBallLog I M μ x)) 0 1 := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let γ : ℝ → M := fun s ↦
    riemannianExp I M μ ((1 - s) • (t • v) + s • riemannianBallLog I M μ x)
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 1) := by
    have hline : ContDiff ℝ ∞ (fun s : ℝ ↦
        (1 - s) • (t • v) + s • riemannianBallLog I M μ x) :=
      ((contDiff_const.sub contDiff_id).smul contDiff_const).add
        (contDiff_id.smul contDiff_const)
    refine ((contMDiffOn_riemannianExp (I := I) μ).comp hline.contMDiff.contMDiffOn
      fun s hs ↦ hseg ?_).of_le (by simp)
    rw [segment_eq_image]
    exact ⟨s, hs, rfl⟩
  have hcs : pathELength I γ 0 1 ≤ ENNReal.ofReal √(2 * energy I γ 0 1) := by
    simpa using hγ.pathELength_le_ofReal_sqrt_energy Subset.rfl
  have hne : pathELength I γ 0 1 ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hcs
  have hγ0 : γ 0 = riemannianExp I M μ (t • v) := by simp [γ]
  have hγ1 : γ 1 = x := by simp [γ, riemannianExp_riemannianBallLog hx]
  have hdist : dist (riemannianExp I M μ (t • v)) x ≤ √(2 * energy I γ 0 1) := by
    calc dist (riemannianExp I M μ (t • v)) x
        ≤ (pathELength I γ 0 1).toReal :=
          TauCeti.IsRiemannianManifold.dist_le_toReal_pathELength I hγ hγ0 hγ1 zero_le_one hne
      _ ≤ (ENNReal.ofReal √(2 * energy I γ 0 1)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hcs
      _ = √(2 * energy I γ 0 1) := ENNReal.toReal_ofReal (Real.sqrt_nonneg _)
  have hE : 0 ≤ 2 * energy I γ 0 1 := mul_nonneg two_pos.le (energy_nonneg γ zero_le_one)
  calc dist (riemannianExp I M μ (t • v)) x ^ 2
      ≤ √(2 * energy I γ 0 1) ^ 2 :=
        sq_le_sq' (by linarith [dist_nonneg (x := riemannianExp I M μ (t • v)) (y := x)]) hdist
    _ = 2 * energy I γ 0 1 := Real.sq_sqrt hE

/-- At `t = 0`, twice the energy of the radial geodesic from `μ` to `x` equals `dist μ x ^ 2`. -/
theorem two_mul_energy_riemannianBallLog_zero
    {μ x : M} (hx : x ∈ Metric.eball μ (injectivityRadiusAt I M μ)) :
    2 * energy I (fun s : ℝ ↦ riemannianExp I M μ (s • riemannianBallLog I M μ x)) 0 1 =
      dist μ x ^ 2 := by
  have hw : riemannianBallLog I M μ x ∈ injectivityBall I M μ := riemannianBallLog_mem hx
  have h0 : (0 : ℝ) ∈ geodesicInterval I M μ (riemannianBallLog I M μ x) :=
    zero_mem_geodesicInterval
  have h1 : (1 : ℝ) ∈ geodesicInterval I M μ (riemannianBallLog I M μ x) :=
    mem_expDomain_iff.mp ((isNormalDomain_injectivityBall μ).subset_expDomain hw)
  have hcurve : (fun s : ℝ ↦ riemannianExp I M μ (s • riemannianBallLog I M μ x)) =
      maximalGeodesic I M μ (riemannianBallLog I M μ x) :=
    funext (riemannianExp_smul μ (riemannianBallLog I M μ x))
  rw [hcurve, energy_maximalGeodesic h0 h1, dist_eq_norm_riemannianBallLog hx]
  ring

omit [CompleteSpace M] in
/-- Helper: a function continuous on an open ball supporting `Q` a.e. is `AEStronglyMeasurable`. -/
private lemma aestronglyMeasurable_of_continuousOn_eball
    [MeasurableSpace M] [OpensMeasurableSpace M]
    {Q : Measure M} {μ : M} {R : ℝ≥0∞} (hQ : ∀ᵐ x ∂Q, x ∈ Metric.eball μ R)
    {F : Type*} [NormedAddCommGroup F] [SecondCountableTopology F]
    {φ : M → F} (hφ : ContinuousOn φ (Metric.eball μ R)) :
    AEStronglyMeasurable φ Q := by
  rw [← Measure.restrict_eq_self_of_ae_mem hQ]
  exact hφ.aestronglyMeasurable Metric.isOpen_eball.measurableSet

omit [ChartedSpace H M] [I.Boundaryless]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] in
/-- Helper: if `Q` is a finite measure supported `Q`-a.e. in `Metric.eball μ (ENNReal.ofReal r)`
(`0 < r`), then `x ↦ dist p x ^ 2` is integrable for every `p : M`. -/
private lemma integrable_dist_sq_of_ae_mem_eball
    [MeasurableSpace M] [OpensMeasurableSpace M]
    {Q : Measure M} [IsFiniteMeasure Q]
    {μ : M} {r : ℝ} (hr : 0 < r) (hQ : ∀ᵐ x ∂Q, x ∈ Metric.eball μ (ENNReal.ofReal r))
    (p : M) :
    Integrable (fun x ↦ dist p x ^ 2) Q := by
  refine Integrable.of_bound
    (((continuous_const.dist continuous_id).pow 2).measurable.aestronglyMeasurable)
    ((dist p μ + r) ^ 2) ?_
  filter_upwards [hQ] with x hx
  have hdx : dist μ x < r := by
    rw [mem_eball', edist_dist] at hx
    exact (ENNReal.ofReal_lt_ofReal_iff hr).mp hx
  have htri : dist p x ≤ dist p μ + r := (dist_triangle p μ x).trans (by linarith)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ dist_nonneg htri 2

/-- **Karcher first-order optimality for local minimizers.** If `Q` is a finite measure supported
`Q`-a.e. in `Metric.eball μ (ENNReal.ofReal r)` with `0 < r` and
`ENNReal.ofReal r < injectivityRadiusAt I M μ`, and `μ` locally minimizes
`p ↦ ∫ x, dist x p ^ 2 ∂Q`, then `∫ x, riemannianBallLog I M μ x ∂Q = 0`. -/
theorem integral_riemannianBallLog_eq_zero_of_isLocalMin_dist_sq
    [MeasurableSpace M] [OpensMeasurableSpace M]
    {Q : Measure M} [IsFiniteMeasure Q]
    {μ : M} {r : ℝ} (hr : 0 < r) (hlt : ENNReal.ofReal r < injectivityRadiusAt I M μ)
    (hQ : ∀ᵐ x ∂Q, x ∈ Metric.eball μ (ENNReal.ofReal r))
    (hmin : IsLocalMin (fun p : M ↦ ∫ x, dist x p ^ 2 ∂Q) μ) :
    ∫ x, riemannianBallLog I M μ x ∂Q = 0 := by
  have hlog_int : Integrable (riemannianBallLog I M μ) Q := by
    refine Integrable.of_bound (aestronglyMeasurable_of_continuousOn_eball hQ
      ((continuousOn_riemannianBallLog μ).mono (Metric.eball_subset_eball hlt.le))) r ?_
    filter_upwards [hQ] with x hx
    have hx' : x ∈ Metric.eball μ (injectivityRadiusAt I M μ) :=
      Metric.eball_subset_eball hlt.le hx
    rw [mem_eball', edist_eq_enorm_riemannianBallLog hx', ← ofReal_norm] at hx
    exact ((ENNReal.ofReal_lt_ofReal_iff hr).mp hx).le
  have hdist_int : ∀ p : M, Integrable (fun x ↦ dist x p ^ 2) Q := fun p ↦ by
    simpa only [dist_comm] using integrable_dist_sq_of_ae_mem_eball hr hQ p
  have hinner_zero : ∀ v : TangentSpace I μ,
      inner ℝ v (∫ x, riemannianBallLog I M μ x ∂Q) = 0 := by
    intro v
    obtain ⟨δ, hδ, M₀, C, _, _, hseg, hE, g', hg', hderiv_g', hg'0⟩ :=
      exists_uniform_hasDerivAt_energy_riemannianBallLog hr hlt v
    let Evar : ℝ → M → ℝ := fun t x ↦ 2 * energy I (fun s : ℝ ↦
      riemannianExp I M μ ((1 - s) • (t • v) + s • riemannianBallLog I M μ x)) 0 1
    let E'var : ℝ → M → ℝ := fun t x ↦ 2 * g' x t
    have hEt_int : ∀ t ∈ Metric.ball (0 : ℝ) δ, Integrable (Evar t) Q := by
      intro t ht
      refine Integrable.of_bound
        (aestronglyMeasurable_of_continuousOn_eball hQ ((hE t ht).1.const_mul 2))
        (2 * M₀) ?_
      filter_upwards [hQ] with x hx
      change ‖2 * energy I (fun s : ℝ ↦ riemannianExp I M μ
        ((1 - s) • (t • v) + s • riemannianBallLog I M μ x)) 0 1‖ ≤ 2 * M₀
      rw [norm_mul, Real.norm_of_nonneg two_pos.le]
      exact mul_le_mul_of_nonneg_left ((hE t ht).2 x hx) two_pos.le
    have hderiv_int : HasDerivAt (fun t : ℝ ↦ ∫ x, Evar t x ∂Q) (∫ x, E'var 0 x ∂Q) 0 := by
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := E'var)
        (Metric.ball_mem_nhds 0 hδ) ?_ (hEt_int 0 (Metric.mem_ball_self hδ))
        (aestronglyMeasurable_of_continuousOn_eball hQ
          ((hg' 0 (Metric.mem_ball_self hδ)).const_mul 2))
        ?_ (integrable_const (2 * C)) ?_).2
      · filter_upwards [Metric.ball_mem_nhds 0 hδ] with t ht
        exact (hEt_int t ht).aestronglyMeasurable
      · filter_upwards [hQ] with x hx t ht
        change ‖2 * g' x t‖ ≤ 2 * C
        rw [norm_mul, Real.norm_of_nonneg two_pos.le]
        exact mul_le_mul_of_nonneg_left (hderiv_g' x hx t ht).2 two_pos.le
      · filter_upwards [hQ] with x hx t ht
        exact (hderiv_g' x hx t ht).1.const_mul 2
    have hint_eq : ∫ x, E'var 0 x ∂Q = -2 * inner ℝ v (∫ x, riemannianBallLog I M μ x ∂Q) := by
      have hae : (fun x ↦ E'var 0 x) =ᶠ[ae Q]
          fun x ↦ -2 * inner ℝ v (riemannianBallLog I M μ x) := by
        filter_upwards [hQ] with x hx
        change 2 * g' x 0 = -2 * inner ℝ v (riemannianBallLog I M μ x)
        rw [hg'0 x hx]
        ring
      rw [integral_congr_ae hae, integral_const_mul]
      have hcomm := (innerSL ℝ v).integral_comp_comm hlog_int
      simp only [innerSL_apply_apply] at hcomm
      rw [hcomm]
    have hlocal : IsLocalMin (fun t : ℝ ↦ ∫ x, Evar t x ∂Q) 0 := by
      have h0_eq : ∫ x, Evar 0 x ∂Q = ∫ x, dist x μ ^ 2 ∂Q := by
        refine integral_congr_ae ?_
        filter_upwards [hQ] with x hx
        have hx' : x ∈ Metric.eball μ (injectivityRadiusAt I M μ) :=
          Metric.eball_subset_eball hlt.le hx
        change 2 * energy I (fun s : ℝ ↦ riemannianExp I M μ
          ((1 - s) • ((0 : ℝ) • v) + s • riemannianBallLog I M μ x)) 0 1 = dist x μ ^ 2
        have hcurve : (fun s : ℝ ↦ riemannianExp I M μ
            ((1 - s) • ((0 : ℝ) • v) + s • riemannianBallLog I M μ x)) =
            fun s : ℝ ↦ riemannianExp I M μ (s • riemannianBallLog I M μ x) := by
          funext s
          simp
        rw [hcurve, two_mul_energy_riemannianBallLog_zero hx', dist_comm]
      have hcont_exp : ContinuousAt (fun t : ℝ ↦ riemannianExp I M μ (t • v)) 0 :=
        (contMDiffAt_riemannianExp_smul_zero μ v).continuousAt
      have h0exp : riemannianExp I M μ ((0 : ℝ) • v) = μ := by simp
      have hmem_nhds : (fun t : ℝ ↦ riemannianExp I M μ (t • v)) ⁻¹'
          {p | ∫ x, dist x μ ^ 2 ∂Q ≤ ∫ x, dist x p ^ 2 ∂Q} ∈ 𝓝 (0 : ℝ) :=
        hcont_exp.preimage_mem_nhds (h0exp.symm ▸ hmin)
      filter_upwards [Metric.ball_mem_nhds 0 hδ, hmem_nhds] with t ht hpt
      have hle_int : ∫ x, dist x (riemannianExp I M μ (t • v)) ^ 2 ∂Q ≤ ∫ x, Evar t x ∂Q := by
        refine integral_mono_ae (hdist_int _) (hEt_int t ht) ?_
        filter_upwards [hQ] with x hx
        have hx' : x ∈ Metric.eball μ (injectivityRadiusAt I M μ) :=
          Metric.eball_subset_eball hlt.le hx
        rw [dist_comm]
        exact dist_riemannianExp_sq_le_energy hx' v (hseg t ht x hx)
      exact h0_eq.trans_le (hpt.trans hle_int)
    have hzero := hlocal.hasDerivAt_eq_zero (hderiv_int.congr_deriv hint_eq)
    linarith
  exact inner_self_eq_zero.mp (hinner_zero (∫ x, riemannianBallLog I M μ x ∂Q))

/-- **Karcher first-order optimality for global minimizers.** If `Q` is a finite measure supported
`Q`-a.e. in `Metric.eball μ (ENNReal.ofReal r)` with `0 < r` and
`ENNReal.ofReal r < injectivityRadiusAt I M μ`, and `μ` globally minimizes
`p ↦ ∫ x, dist p x ^ 2 ∂Q`, then `∫ x, riemannianBallLog I M μ x ∂Q = 0`. -/
theorem integral_riemannianBallLog_eq_zero_of_isMin_dist_sq
    [MeasurableSpace M] [OpensMeasurableSpace M]
    {Q : Measure M} [IsFiniteMeasure Q]
    {μ : M} {r : ℝ} (hr : 0 < r) (hlt : ENNReal.ofReal r < injectivityRadiusAt I M μ)
    (hQ : ∀ᵐ x ∂Q, x ∈ Metric.eball μ (ENNReal.ofReal r))
    (hmin : IsMinOn (fun p : M ↦ ∫ x, dist p x ^ 2 ∂Q) Set.univ μ) :
    ∫ x, riemannianBallLog I M μ x ∂Q = 0 := by
  have hmin' : IsLocalMin (fun p : M ↦ ∫ x, dist x p ^ 2 ∂Q) μ := by
    have hfun : (fun p : M ↦ ∫ x, dist x p ^ 2 ∂Q) = fun p : M ↦ ∫ x, dist p x ^ 2 ∂Q := by
      funext p
      simp_rw [dist_comm]
    rw [hfun]
    exact hmin.isLocalMin univ_mem
  exact integral_riemannianBallLog_eq_zero_of_isLocalMin_dist_sq hr hlt hQ hmin'

/-- **Karcher first-order optimality for quadratic Fréchet barycenters.** If `Q` is a finite
measure supported `Q`-a.e. in `Metric.eball μ (ENNReal.ofReal r)` with `0 < r` and
`ENNReal.ofReal r < injectivityRadiusAt I M μ`, and `TauCeti.IsFrechetBarycenter 2 Q μ`, then
`∫ x, riemannianBallLog I M μ x ∂Q = 0`. -/
theorem integral_riemannianBallLog_eq_zero_of_isFrechetBarycenter
    [MeasurableSpace M] [OpensMeasurableSpace M]
    {Q : Measure M} [IsFiniteMeasure Q]
    {μ : M} {r : ℝ} (hr : 0 < r) (hlt : ENNReal.ofReal r < injectivityRadiusAt I M μ)
    (hQ : ∀ᵐ x ∂Q, x ∈ Metric.eball μ (ENNReal.ofReal r))
    (hμ : IsFrechetBarycenter 2 Q μ) :
    ∫ x, riemannianBallLog I M μ x ∂Q = 0 := by
  have hfp_eq : ∀ p : M, frechetPower 2 Q p = ENNReal.ofReal (∫ x, dist p x ^ 2 ∂Q) := by
    intro p
    rw [frechetPower_def,
      ofReal_integral_eq_lintegral_ofReal (integrable_dist_sq_of_ae_mem_eball hr hQ p)
        (ae_of_all Q fun x ↦ sq_nonneg (dist p x))]
    refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.toReal_ofNat, edist_dist,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]
  have hm : ∀ z : M, AEMeasurable (fun y ↦ edist z y) Q := fun z ↦
    (continuous_const.edist continuous_id).measurable.aemeasurable
  have hle := ((isFrechetBarycenter_iff_forall_frechetPower_le
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top hm).mp hμ).2
  have hmin : IsMinOn (fun p : M ↦ ∫ x, dist p x ^ 2 ∂Q) Set.univ μ := by
    intro p _
    have hp_nonneg : 0 ≤ ∫ x, dist p x ^ 2 ∂Q := integral_nonneg fun x ↦ sq_nonneg (dist p x)
    have hfp := hle p
    rw [hfp_eq μ, hfp_eq p] at hfp
    exact (ENNReal.ofReal_le_ofReal_iff hp_nonneg).mp hfp
  exact integral_riemannianBallLog_eq_zero_of_isMin_dist_sq hr hlt hQ hmin

end FirstVariationAndKarcher

end RiemannianGeometry

end
