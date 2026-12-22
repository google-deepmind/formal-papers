module

public import PaperLib.Geometry.SmoothBoundary.MeanCurvature
public import PaperLib.Geometry.SmoothBoundary.OuterMinimizing
public import PaperLib.Meta.Megatheorem

import PaperLib.Geometry.SmoothBoundary.Comparison
import PaperLib.Geometry.SmoothBoundary.Stationarity
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Huisken's Minkowski Inequality and Round-Ball Rigidity for Outer-Minimizing Smooth Domains

This module formalizes the Euclidean boundary Minkowski inequality predicate, its three-dimensional
reformulation `(16 π P(Ω)) ^ (1 / 2) ≤ ∫_{∂Ω} H_{∂Ω} dσ`, base cases (under standard Lean
axioms) and hypothesis-sharpness counterexamples, the single atomic strict Huisken–Minkowski
inequality for nonempty non-ball outer-minimizing smooth domains (`megatheorem` via
Agostiniani–Fogagnolo–Mazzieri 2022), and its `@[megatheorem_corollary]` consequences (the full
Minkowski inequality, round-ball equality rigidity, and their three-dimensional and convex-domain
specializations):

1. **Minkowski inequality predicate, symmetries, and disjoint unions (under standard Lean axioms)**:
   `SatisfiesMinkowskiInequality Ω` packages nonnegativity of the total boundary mean curvature
   `0 ≤ ∫_{∂Ω} H_{∂Ω} dσ` together with the sharp `n`-dimensional Euclidean Minkowski comparison
   `((n : ℝ) - 1) ^ (n - 1) |S^{n-1}| |∂Ω| ^ (n - 2) ≤ (∫_{∂Ω} H_{∂Ω} dσ) ^ (n - 1)`. Including
   nonnegativity of `∫_{∂Ω} H_{∂Ω} dσ` eliminates even-exponent sign ambiguity in odd ambient
   dimensions (in particular `n = 3`, where `n - 1 = 2` is even). We establish invariance under
   rigid motions (`satisfiesMinkowskiInequality_affineIsometryEquiv_image_iff`) and additivity of
   surface measure and total mean curvature across disjoint compact smooth-boundary domains
   (`IsCompactSmoothDomain.surfaceMeasure_interior_union_of_disjoint`,
   `IsCompactSmoothDomain.integral_boundaryMeanCurvature_union_of_disjoint`).
2. **Three-dimensional reformulation (`n = 3`)**:
   Evaluating `|S²| = 4 π` (`surfaceMeasure_ball_three_real_univ`) and identifying De Giorgi's
   perimeter `P(Ω)` with `(surfaceMeasure (interior Ω)) univ` yields the exact standard Lean axioms
   equivalences `satisfiesMinkowskiInequality_three_iff` and
   `satisfiesMinkowskiInequality_three_iff_rpow` between `SatisfiesMinkowskiInequality Ω` and
   `(16 π P(Ω)) ^ (1 / 2) ≤ ∫_{∂Ω} H_{∂Ω} dσ`.
3. **Base cases and hypothesis-sharpness counterexamples (under standard Lean axioms)**:
   * Round closed balls satisfy `SatisfiesMinkowskiInequality` with equality
     (`satisfiesMinkowskiInequality_closedBall`, `minkowski_three_equality_closedBall`).
   * Dropping `IsOuterMinimizing` breaks `SatisfiesMinkowskiInequality`: the concentric spherical
     shell `closedBall 0 2 \ ball 0 1 ⊆ ℝ³` is a nonempty compact smooth-boundary domain failing
     both `IsOuterMinimizing` and `SatisfiesMinkowskiInequality`
     (`not_satisfiesMinkowskiInequality_annulus_three`,
     `integral_boundaryMeanCurvature_lt_sqrt_annulus_three`).
   * Disconnected unions of separated balls satisfy `SatisfiesMinkowskiInequality` with strict
     inequality (`satisfiesMinkowskiInequality_disjoint_unitClosedBalls_three`,
     `minkowski_strict_lt_disjoint_unitClosedBalls_three`, `minkowski_strict_lt_two_balls_three`).
   * Dropping `Ω.Nonempty` in round-ball equality rigidity (`n ≥ 3`) or lowering `3 ≤ n` to
     `n = 2` on `∅` fails (`minkowski_equality_empty`, `not_exists_closedBall_pos_eq_empty`,
     `not_satisfiesMinkowskiInequality_empty_two`).
4. **Canonical missing-pillar `megatheorem` and `@[megatheorem_corollary]` consequences**:
   `PaperLib.SmoothBoundary.agostinianiFogagnoloMazzieri_minkowski_strict_of_ne_closedBall` states
   the strict Euclidean Minkowski inequality for nonempty non-ball outer-minimizing compact
   smooth-boundary domains in `ℝⁿ` (`n ≥ 3`). Combined with outer-minimizing mean convexity
   (`IsCompactSmoothDomain.isMeanConvex_of_isOuterMinimizing`), round-ball calibration, and the
   empty-set case (all under standard Lean axioms), it implies both
   `agostinianiFogagnoloMazzieri_minkowski_inequality` and
   `agostinianiFogagnoloMazzieri_minkowski_eq_iff_closedBall`, together with
   `huisken_minkowski_three`, `huisken_minkowski_three_rpow`,
   `huisken_minkowski_three_eq_iff_closedBall`, `huisken_minkowski_three_rpow_eq_iff_closedBall`,
   and the classical convex-body Minkowski theorems (`minkowski_inequality_of_convex`,
   `minkowski_eq_iff_closedBall_of_convex`, `huisken_minkowski_three_of_convex`,
   `huisken_minkowski_three_eq_iff_closedBall_of_convex`).

## Main definitions

* `PaperLib.SmoothBoundary.SatisfiesMinkowskiInequality`

## Main results

* `PaperLib.SmoothBoundary.satisfiesMinkowskiInequality_affineIsometryEquiv_image_iff`
* `PaperLib.SmoothBoundary.IsCompactSmoothDomain.integral_boundaryMeanCurvature_union_of_disjoint`
* `PaperLib.SmoothBoundary.surfaceMeasure_ball_three_real_univ`
* `PaperLib.SmoothBoundary.satisfiesMinkowskiInequality_three_iff`
* `PaperLib.SmoothBoundary.satisfiesMinkowskiInequality_three_iff_rpow`
* `PaperLib.SmoothBoundary.satisfiesMinkowskiInequality_closedBall`
* `PaperLib.SmoothBoundary.minkowski_three_equality_closedBall`
* `PaperLib.SmoothBoundary.not_satisfiesMinkowskiInequality_annulus_three`
* `PaperLib.SmoothBoundary.minkowski_strict_lt_disjoint_unitClosedBalls_three`
* `PaperLib.SmoothBoundary.minkowski_strict_lt_two_balls_three`
* `PaperLib.SmoothBoundary.minkowski_equality_empty`
* `PaperLib.SmoothBoundary.not_satisfiesMinkowskiInequality_empty_two`
* Non-degeneracy witness:
`PaperLib.SmoothBoundary.exists_nonempty_isCompactSmoothDomain_isOuterMinimizing_minkowski_equality`
* `PaperLib.SmoothBoundary.agostinianiFogagnoloMazzieri_minkowski_strict_of_ne_closedBall`
* `PaperLib.SmoothBoundary.agostinianiFogagnoloMazzieri_minkowski_inequality`
* `PaperLib.SmoothBoundary.agostinianiFogagnoloMazzieri_minkowski_eq_iff_closedBall`
* `PaperLib.SmoothBoundary.huisken_minkowski_three`
* `PaperLib.SmoothBoundary.huisken_minkowski_three_rpow`
* `PaperLib.SmoothBoundary.huisken_minkowski_three_eq_iff_closedBall`
* `PaperLib.SmoothBoundary.huisken_minkowski_three_rpow_eq_iff_closedBall`
* `PaperLib.SmoothBoundary.minkowski_inequality_of_convex`
* `PaperLib.SmoothBoundary.minkowski_eq_iff_closedBall_of_convex`
* `PaperLib.SmoothBoundary.huisken_minkowski_three_of_convex`
* `PaperLib.SmoothBoundary.huisken_minkowski_three_eq_iff_closedBall_of_convex`

## References

* V. Agostiniani, M. Fogagnolo, L. Mazzieri, *Minkowski Inequalities via Nonlinear Potential
  Theory*, Arch. Ration. Mech. Anal. **244** (2022), no. 1, 51–85, Theorem 1.1 & Corollary 1.3,
  DOI: `10.1007/s00205-022-01756-6`.
* G. Huisken, T. Ilmanen, *The inverse mean curvature flow and the Riemannian Penrose inequality*,
  J. Differential Geom. **59** (2001), no. 3, 353–437, DOI: `10.4310/jdg/1090349447`.
* H. Minkowski, *Volumen und Oberfläche*, Math. Ann. **57** (1903), 447–495.
* Otis Chodosh, Ian Ruohoniemi, *On minimizers in the liquid drop model*, arXiv:2401.04822
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Measure Metric Module Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Manifold

namespace PaperLib.SmoothBoundary

open TauCeti.PDE

/-! ### 0. Canonical Missing-Pillar `megatheorem` -/

/-- **Strict Huisken–Minkowski Inequality for Non-Ball Outer-Minimizing Smooth Domains**
(G. Huisken; V. Agostiniani, M. Fogagnolo, and L. Mazzieri, *Minkowski Inequalities via
Nonlinear Potential Theory*, Arch. Ration. Mech. Anal. **244** (2022), no. 1, 51–85,
Theorem 1.1 & Corollary 1.3, DOI: `10.1007/s00205-022-01756-6`): for every dimension `n ≥ 3` and
every nonempty compact smooth-boundary outer-minimizing domain `Ω ⊆ ℝⁿ` that is not a
positive-radius closed Euclidean ball, the Euclidean Minkowski inequality holds strictly:
`((n : ℝ) - 1) ^ (n - 1) * |S^{n-1}| * |∂Ω| ^ (n - 2) < (∫_{∂Ω} H_{∂Ω} dσ) ^ (n - 1)`.
Proved via nonlinear `p`-capacitary potential theory (`p → 1⁺`) and asymptotic monotonicity along
level sets on `ℝⁿ \ Ω`, together with the round-ball equality rigidity analysis. -/
megatheorem agostinianiFogagnoloMazzieri_minkowski_strict_of_ne_closedBall
    {n : ℕ} (hn : 3 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsCompactSmoothDomain Ω) (hOM : IsOuterMinimizing Ω) (hne : Ω.Nonempty)
    (hnb : ¬ ∃ (c : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r ∧ Ω = closedBall c r) :
    ((n : ℝ) - 1) ^ (n - 1) *
        (surfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).real univ *
        ((surfaceMeasure (interior Ω)).real univ) ^ (n - 2) <
      (∫ x, boundaryMeanCurvature Ω x ∂surfaceMeasure (interior Ω)) ^ (n - 1)

/-! ### 1. Minkowski Inequality Predicate, Rigid Motions, and Disjoint Unions (under standard Lean
  axioms) -/

section MinkowskiInequalityPredicate

variable {n : ℕ} {Ω Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))}

/-- A subset `Ω ⊆ ℝⁿ` **satisfies the Minkowski inequality** if its total boundary mean curvature
is nonnegative (`0 ≤ ∫ x, boundaryMeanCurvature Ω x ∂surfaceMeasure (interior Ω)`) and controls its
boundary area via the sharp Euclidean round-ball comparison
`((n : ℝ) - 1) ^ (n - 1) * |S^{n-1}| * |∂Ω| ^ (n - 2) ≤ (∫_{∂Ω} H_{∂Ω} dσ) ^ (n - 1)`.
Including nonnegativity of the mean-curvature integral eliminates even-exponent sign ambiguity in
odd ambient dimensions (such as `n = 3`, where `n - 1 = 2` is even). -/
def SatisfiesMinkowskiInequality (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  0 ≤ ∫ x, boundaryMeanCurvature Ω x ∂surfaceMeasure (interior Ω) ∧
    ((n : ℝ) - 1) ^ (n - 1) *
        (surfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).real univ *
        ((surfaceMeasure (interior Ω)).real univ) ^ (n - 2) ≤
      (∫ x, boundaryMeanCurvature Ω x ∂surfaceMeasure (interior Ω)) ^ (n - 1)

theorem satisfiesMinkowskiInequality_def :
    SatisfiesMinkowskiInequality Ω ↔
      0 ≤ ∫ x, boundaryMeanCurvature Ω x ∂surfaceMeasure (interior Ω) ∧
        ((n : ℝ) - 1) ^ (n - 1) *
            (surfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).real univ *
            ((surfaceMeasure (interior Ω)).real univ) ^ (n - 2) ≤
          (∫ x, boundaryMeanCurvature Ω x ∂surfaceMeasure (interior Ω)) ^ (n - 1) := by
  rw [SatisfiesMinkowskiInequality]

@[grind =]
theorem satisfiesMinkowskiInequality_iff :
    SatisfiesMinkowskiInequality Ω ↔
      0 ≤ ∫ x, boundaryMeanCurvature Ω x ∂surfaceMeasure (interior Ω) ∧
        ((n : ℝ) - 1) ^ (n - 1) *
            (surfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).real univ *
            ((surfaceMeasure (interior Ω)).real univ) ^ (n - 2) ≤
          (∫ x, boundaryMeanCurvature Ω x ∂surfaceMeasure (interior Ω)) ^ (n - 1) :=
  satisfiesMinkowskiInequality_def

/-- Nonnegativity of the total boundary mean curvature of any set satisfying
`SatisfiesMinkowskiInequality`. -/
theorem SatisfiesMinkowskiInequality.integral_boundaryMeanCurvature_nonneg
    (h : SatisfiesMinkowskiInequality Ω) :
    0 ≤ ∫ x, boundaryMeanCurvature Ω x ∂surfaceMeasure (interior Ω) :=
  (satisfiesMinkowskiInequality_def.mp h).1

/-- Power-form Euclidean Minkowski inequality extracted from `SatisfiesMinkowskiInequality`. -/
theorem SatisfiesMinkowskiInequality.pow_le_integral_boundaryMeanCurvature_pow
    (h : SatisfiesMinkowskiInequality Ω) :
    ((n : ℝ) - 1) ^ (n - 1) *
        (surfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).real univ *
        ((surfaceMeasure (interior Ω)).real univ) ^ (n - 2) ≤
      (∫ x, boundaryMeanCurvature Ω x ∂surfaceMeasure (interior Ω)) ^ (n - 1) :=
  (satisfiesMinkowskiInequality_def.mp h).2

/-- `SatisfiesMinkowskiInequality` depends on `Ω` only through `interior Ω`. -/
theorem satisfiesMinkowskiInequality_interior_iff :
    SatisfiesMinkowskiInequality (interior Ω) ↔ SatisfiesMinkowskiInequality Ω := by
  simp [satisfiesMinkowskiInequality_def]

private theorem measurePreserving_surfaceMeasure_interior_affineIsometryEquiv
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    MeasurePreserving e (surfaceMeasure (interior Ω)) (surfaceMeasure (interior (e '' Ω))) := by
  have hmp : MeasurePreserving e μHE[n - 1] μHE[n - 1] :=
    e.toIsometryEquiv.measurePreserving_euclideanHausdorffMeasure (n - 1)
  have hint : interior (e '' Ω) = e '' interior Ω := (e.toHomeomorph.image_interior Ω).symm
  have hfr : frontier (interior (e '' Ω)) = e '' frontier (interior Ω) := by
    rw [hint]
    exact (e.toHomeomorph.image_frontier (interior Ω)).symm
  have hfr_meas : MeasurableSet (e '' frontier (interior Ω)) :=
    (e.toHomeomorph.isClosedEmbedding.isClosedMap _ isClosed_frontier).measurableSet
  refine ⟨e.continuous.measurable, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply e.continuous.measurable hs, surfaceMeasure_def, surfaceMeasure_def, hfr,
    Measure.restrict_apply (hs.preimage e.continuous.measurable), Measure.restrict_apply hs]
  have hpre : e ⁻¹' s ∩ frontier (interior Ω) = e ⁻¹' (s ∩ e '' frontier (interior Ω)) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_image]
    exact ⟨fun ⟨hxs, hxfr⟩ ↦ ⟨hxs, x, hxfr, rfl⟩,
      fun ⟨hxs, y, hyfr, hye⟩ ↦ ⟨hxs, e.injective hye ▸ hyfr⟩⟩
  rw [hpre, hmp.measure_preimage (hs.inter hfr_meas).nullMeasurableSet]

/-- Ambient affine isometries preserve `(surfaceMeasure (interior Ω)).real univ`. -/
theorem surfaceMeasure_interior_affineIsometryEquiv_image_real_univ
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    (surfaceMeasure (interior (e '' Ω))).real univ =
      (surfaceMeasure (interior Ω)).real univ := by
  have hmp := measurePreserving_surfaceMeasure_interior_affineIsometryEquiv e Ω
  rw [Measure.real_def, Measure.real_def, ← hmp.map_eq,
    Measure.map_apply e.continuous.measurable MeasurableSet.univ, preimage_univ]

/-- Ambient affine isometries preserve the total boundary mean-curvature integral
`∫ x, boundaryMeanCurvature Ω x ∂surfaceMeasure (interior Ω)`. -/
theorem integral_boundaryMeanCurvature_affineIsometryEquiv_image
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    ∫ y, boundaryMeanCurvature (e '' Ω) y ∂surfaceMeasure (interior (e '' Ω)) =
      ∫ x, boundaryMeanCurvature Ω x ∂surfaceMeasure (interior Ω) := by
  have hmp := measurePreserving_surfaceMeasure_interior_affineIsometryEquiv e Ω
  rw [← hmp.integral_comp e.toHomeomorph.measurableEmbedding
    (fun y ↦ boundaryMeanCurvature (e '' Ω) y)]
  simp only [boundaryMeanCurvature_affineIsometryEquiv_image]

/-- `SatisfiesMinkowskiInequality` is preserved forward along ambient affine isometries. -/
theorem SatisfiesMinkowskiInequality.affineIsometryEquiv_image
    (hΩ : SatisfiesMinkowskiInequality Ω)
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)) :
    SatisfiesMinkowskiInequality (e '' Ω) := by
  rw [satisfiesMinkowskiInequality_def,
    integral_boundaryMeanCurvature_affineIsometryEquiv_image,
    surfaceMeasure_interior_affineIsometryEquiv_image_real_univ]
  exact satisfiesMinkowskiInequality_def.mp hΩ

/-- Rigid-motion invariance of `SatisfiesMinkowskiInequality` under any ambient affine isometry
equivalence `e : ℝⁿ ≃ᵃⁱ[ℝ] ℝⁿ`. -/
@[grind =]
theorem satisfiesMinkowskiInequality_affineIsometryEquiv_image_iff
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    SatisfiesMinkowskiInequality (e '' Ω) ↔ SatisfiesMinkowskiInequality Ω := by
  rw [satisfiesMinkowskiInequality_def, satisfiesMinkowskiInequality_def,
    integral_boundaryMeanCurvature_affineIsometryEquiv_image,
    surfaceMeasure_interior_affineIsometryEquiv_image_real_univ]

/-- For disjoint compact smooth-boundary domains `Ω₁` and `Ω₂`, `interior (Ω₁ ∪ Ω₂)` splits as
`interior Ω₁ ∪ interior Ω₂`. -/
theorem IsCompactSmoothDomain.interior_union_of_disjoint (h₁ : IsCompactSmoothDomain Ω₁)
    (h₂ : IsCompactSmoothDomain Ω₂) (hdisj : Disjoint Ω₁ Ω₂) :
    interior (Ω₁ ∪ Ω₂) = interior Ω₁ ∪ interior Ω₂ := by
  refine Subset.antisymm (fun x hx ↦ ?_)
    (union_subset (interior_mono subset_union_left) (interior_mono subset_union_right))
  rcases (interior_subset hx : x ∈ Ω₁ ∪ Ω₂) with hx₁ | hx₂
  · left
    have hsub : interior (Ω₁ ∪ Ω₂) \ Ω₂ ⊆ Ω₁ := fun _ ⟨hy, hy₂⟩ ↦
      (interior_subset hy).resolve_right hy₂
    exact interior_maximal hsub (isOpen_interior.sdiff h₂.isClosed)
      ⟨hx, Disjoint.notMem_of_mem_left hdisj hx₁⟩
  · right
    have hsub : interior (Ω₁ ∪ Ω₂) \ Ω₁ ⊆ Ω₂ := fun _ ⟨hy, hy₁⟩ ↦
      (interior_subset hy).resolve_left hy₁
    exact interior_maximal hsub (isOpen_interior.sdiff h₁.isClosed)
      ⟨hx, Disjoint.notMem_of_mem_right hdisj hx₂⟩

/-- For disjoint compact smooth-boundary domains `Ω₁` and `Ω₂`, `frontier (Ω₁ ∪ Ω₂)` splits as
`frontier Ω₁ ∪ frontier Ω₂`. -/
theorem IsCompactSmoothDomain.frontier_union_of_disjoint (h₁ : IsCompactSmoothDomain Ω₁)
    (h₂ : IsCompactSmoothDomain Ω₂) (hdisj : Disjoint Ω₁ Ω₂) :
    frontier (Ω₁ ∪ Ω₂) = frontier Ω₁ ∪ frontier Ω₂ := by
  have h₁₂ := h₁.union_of_disjoint h₂ hdisj
  rw [h₁₂.frontier_eq_diff, h₁.frontier_eq_diff, h₂.frontier_eq_diff,
    IsCompactSmoothDomain.interior_union_of_disjoint h₁ h₂ hdisj]
  ext x
  simp only [Set.mem_sdiff, mem_union]
  constructor
  · rintro ⟨hx₁ | hx₂, hni⟩
    · exact Or.inl ⟨hx₁, fun hi₁ ↦ hni (Or.inl hi₁)⟩
    · exact Or.inr ⟨hx₂, fun hi₂ ↦ hni (Or.inr hi₂)⟩
  · rintro (⟨hx₁, hni₁⟩ | ⟨hx₂, hni₂⟩)
    · refine ⟨Or.inl hx₁, ?_⟩
      rintro (hi₁ | hi₂)
      · exact hni₁ hi₁
      · exact Disjoint.notMem_of_mem_left hdisj hx₁ (interior_subset hi₂)
    · refine ⟨Or.inr hx₂, ?_⟩
      rintro (hi₁ | hi₂)
      · exact Disjoint.notMem_of_mem_right hdisj hx₂ (interior_subset hi₁)
      · exact hni₂ hi₂

/-- Additivity of `surfaceMeasure` across disjoint compact smooth-boundary domains. -/
theorem IsCompactSmoothDomain.surfaceMeasure_interior_union_of_disjoint
    (h₁ : IsCompactSmoothDomain Ω₁) (h₂ : IsCompactSmoothDomain Ω₂) (hdisj : Disjoint Ω₁ Ω₂) :
    surfaceMeasure (interior (Ω₁ ∪ Ω₂)) =
      surfaceMeasure (interior Ω₁) + surfaceMeasure (interior Ω₂) := by
  have h₁₂ := h₁.union_of_disjoint h₂ hdisj
  have hdisj_fr : Disjoint (frontier Ω₁) (frontier Ω₂) :=
    hdisj.mono h₁.frontier_subset h₂.frontier_subset
  rw [h₁₂.surfaceMeasure_interior, h₁.surfaceMeasure_interior, h₂.surfaceMeasure_interior,
    surfaceMeasure_def, surfaceMeasure_def, surfaceMeasure_def,
    IsCompactSmoothDomain.frontier_union_of_disjoint h₁ h₂ hdisj]
  exact Measure.restrict_union hdisj_fr isClosed_frontier.measurableSet

/-- On `frontier Ω₁`, the boundary mean curvature of a disjoint union `Ω₁ ∪ Ω₂` of compact
smooth-boundary domains (`n ≥ 2`) coincides with `boundaryMeanCurvature Ω₁`. -/
theorem IsCompactSmoothDomain.boundaryMeanCurvature_union_left_of_disjoint (hn : 2 ≤ n)
    (h₁ : IsCompactSmoothDomain Ω₁) (h₂ : IsCompactSmoothDomain Ω₂) (hdisj : Disjoint Ω₁ Ω₂)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω₁) :
    boundaryMeanCurvature (Ω₁ ∪ Ω₂) x = boundaryMeanCurvature Ω₁ x := by
  have h₁₂ := h₁.union_of_disjoint h₂ hdisj
  have hx₁ : x ∈ frontier (interior Ω₁) := h₁.frontier_interior.symm ▸ hx
  have hx₁₂ : x ∈ frontier (interior (Ω₁ ∪ Ω₂)) := by
    rw [h₁₂.frontier_interior, IsCompactSmoothDomain.frontier_union_of_disjoint h₁ h₂ hdisj]
    exact Or.inl hx
  obtain ⟨_, _, hcharts⟩ := isSmoothBoundedDomain_iff.mp h₁.isSmoothBoundedDomain_interior
  obtain ⟨V, φ, hV, hxV, hφ, _, hgrad, hchart⟩ := hcharts x hx₁
  have hx_not₂ : x ∉ Ω₂ := Disjoint.notMem_of_mem_left hdisj (h₁.frontier_subset hx)
  have hchart₁₂ : (V \ Ω₂) ∩ interior (Ω₁ ∪ Ω₂) = (V \ Ω₂) ∩ {y | φ y < 0} := by
    rw [IsCompactSmoothDomain.interior_union_of_disjoint h₁ h₂ hdisj]
    ext y
    simp only [mem_inter_iff, Set.mem_sdiff, mem_union, mem_ofPred]
    constructor
    · rintro ⟨⟨hyV, hy₂⟩, hy₁ | hy₂'⟩
      · exact ⟨⟨hyV, hy₂⟩, (Set.ext_iff.mp hchart y |>.mp ⟨hyV, hy₁⟩).2⟩
      · exact False.elim (hy₂ (interior_subset hy₂'))
    · rintro ⟨⟨hyV, hy₂⟩, hyφ⟩
      exact ⟨⟨hyV, hy₂⟩, Or.inl (Set.ext_iff.mp hchart y |>.mpr ⟨hyV, hyφ⟩).2⟩
  rw [boundaryMeanCurvature_eq_of_definingFunction hn h₁₂.isSmoothBoundedDomain_interior hx₁₂
      (hV.sdiff h₂.isClosed) ⟨hxV, hx_not₂⟩ hφ hgrad hchart₁₂,
    boundaryMeanCurvature_eq_of_definingFunction hn h₁.isSmoothBoundedDomain_interior hx₁
      hV hxV hφ hgrad hchart]

/-- On `frontier Ω₂`, the boundary mean curvature of a disjoint union `Ω₁ ∪ Ω₂` of compact
smooth-boundary domains (`n ≥ 2`) coincides with `boundaryMeanCurvature Ω₂`. -/
theorem IsCompactSmoothDomain.boundaryMeanCurvature_union_right_of_disjoint (hn : 2 ≤ n)
    (h₁ : IsCompactSmoothDomain Ω₁) (h₂ : IsCompactSmoothDomain Ω₂) (hdisj : Disjoint Ω₁ Ω₂)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω₂) :
    boundaryMeanCurvature (Ω₁ ∪ Ω₂) x = boundaryMeanCurvature Ω₂ x := by
  rw [union_comm]
  exact IsCompactSmoothDomain.boundaryMeanCurvature_union_left_of_disjoint
    hn h₂ h₁ hdisj.symm hx

/-- Additivity of the total boundary mean-curvature integral across disjoint compact
smooth-boundary domains (`n ≥ 2`). -/
theorem IsCompactSmoothDomain.integral_boundaryMeanCurvature_union_of_disjoint (hn : 2 ≤ n)
    (h₁ : IsCompactSmoothDomain Ω₁) (h₂ : IsCompactSmoothDomain Ω₂) (hdisj : Disjoint Ω₁ Ω₂) :
    ∫ x, boundaryMeanCurvature (Ω₁ ∪ Ω₂) x ∂surfaceMeasure (interior (Ω₁ ∪ Ω₂)) =
      (∫ x, boundaryMeanCurvature Ω₁ x ∂surfaceMeasure (interior Ω₁)) +
        ∫ x, boundaryMeanCurvature Ω₂ x ∂surfaceMeasure (interior Ω₂) := by
  have hint := integrable_boundaryMeanCurvature hn (h₁.union_of_disjoint h₂ hdisj)
  rw [IsCompactSmoothDomain.surfaceMeasure_interior_union_of_disjoint h₁ h₂ hdisj] at hint ⊢
  obtain ⟨hint₁, hint₂⟩ := integrable_add_measure.mp hint
  rw [integral_add_measure hint₁ hint₂]
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [ae_surfaceMeasure_frontier (interior Ω₁)] with x hx
    exact IsCompactSmoothDomain.boundaryMeanCurvature_union_left_of_disjoint
      hn h₁ h₂ hdisj (h₁.frontier_interior ▸ hx)
  · refine integral_congr_ae ?_
    filter_upwards [ae_surfaceMeasure_frontier (interior Ω₂)] with x hx
    exact IsCompactSmoothDomain.boundaryMeanCurvature_union_right_of_disjoint
      hn h₁ h₂ hdisj (h₂.frontier_interior ▸ hx)

end MinkowskiInequalityPredicate

/-! ### 2. Three-Dimensional Reformulation (`(16 π P(Ω)) ^ (1 / 2) ≤ ∫_{∂Ω} H dσ`) -/

section ThreeDimensionalReformulation

/-- Every compact smooth-boundary domain `Ω ⊆ ℝⁿ` (`n ≥ 2`) has finite De Giorgi perimeter. -/
theorem IsCompactSmoothDomain.perimeter_lt_top {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω) :
    TauCeti.perimeter volume ⊤ Ω < ⊤ := by
  rw [perimeter_eq_surfaceMeasure hn hΩ]
  exact surfaceMeasure_lt_top hn hΩ.isSmoothBoundedDomain_interior

/-- Real-valued De Giorgi perimeter `(TauCeti.perimeter volume ⊤ Ω).toReal` equals
`(surfaceMeasure (interior Ω)).real univ` on every compact smooth-boundary domain (`n ≥ 2`). -/
theorem IsCompactSmoothDomain.perimeter_toReal_eq_surfaceMeasure_real_univ {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω) :
    (TauCeti.perimeter volume ⊤ Ω).toReal = (surfaceMeasure (interior Ω)).real univ := by
  rw [perimeter_eq_surfaceMeasure hn hΩ, Measure.real_def]

/-- Total `ℝ≥0∞` surface measure of the unit open ball `ball 0 1 ⊆ ℝ³` equals `4 π`. -/
theorem surfaceMeasure_ball_three_univ :
    (surfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) univ =
      ENNReal.ofReal (4 * Real.pi) := by
  have hball_eq : surfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) =
      surfaceMeasure (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    rw [← interior_closedBall_eq_ball (by decide) 0 zero_lt_one,
      (isCompactSmoothDomain_closedBall 0 zero_lt_one).surfaceMeasure_interior]
  rw [hball_eq, surfaceMeasure_closedBall (by decide : 2 ≤ 3) 0 zero_lt_one,
    EuclideanSpace.volume_ball_fin_three]
  simp only [ENNReal.ofReal_one, one_pow, mul_one, one_mul]
  rw [show ((3 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 3)]
  congr 1
  ring

/-- Real-valued surface area of the unit sphere `∂(ball 0 1) ⊆ ℝ³` equals `4 π`. -/
@[simp]
theorem surfaceMeasure_ball_three_real_univ :
    (surfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)).real univ = 4 * Real.pi := by
  rw [Measure.real_def, surfaceMeasure_ball_three_univ, ENNReal.toReal_ofReal (by positivity)]

/-- **Three-dimensional Minkowski inequality equivalence (`Real.sqrt` form)**: for any compact
smooth-boundary domain `Ω ⊆ ℝ³`, `SatisfiesMinkowskiInequality Ω` holds if and only if
`Real.sqrt (16 * Real.pi * P(Ω)) ≤ ∫_{∂Ω} H_{∂Ω} dσ`. -/
theorem satisfiesMinkowskiInequality_three_iff
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompactSmoothDomain Ω) :
    SatisfiesMinkowskiInequality Ω ↔
      Real.sqrt (16 * Real.pi * (TauCeti.perimeter volume ⊤ Ω).toReal) ≤
        ∫ x, boundaryMeanCurvature Ω x ∂surfaceMeasure (interior Ω) := by
  rw [satisfiesMinkowskiInequality_def, surfaceMeasure_ball_three_real_univ,
    ← IsCompactSmoothDomain.perimeter_toReal_eq_surfaceMeasure_real_univ
      (by decide : 2 ≤ 3) hΩ]
  set P := (TauCeti.perimeter volume ⊤ Ω).toReal
  set I := ∫ x, boundaryMeanCurvature Ω x ∂surfaceMeasure (interior Ω)
  have hP_nonneg : 0 ≤ 16 * Real.pi * P := by positivity
  have hcoef :
      (((3 : ℕ) : ℝ) - 1) ^ (3 - 1) * (4 * Real.pi) * P ^ (3 - 2) = 16 * Real.pi * P := by
    push_cast
    ring
  rw [hcoef, show (3 - 1 : ℕ) = 2 by rfl]
  refine ⟨fun ⟨hI, hle⟩ ↦ ?_, fun hle ↦ ?_⟩
  · calc Real.sqrt (16 * Real.pi * P)
        ≤ Real.sqrt (I ^ 2) := Real.sqrt_le_sqrt hle
      _ = I := Real.sqrt_sq hI
  · refine ⟨(Real.sqrt_nonneg _).trans hle, ?_⟩
    calc 16 * Real.pi * P
        = Real.sqrt (16 * Real.pi * P) ^ 2 := (Real.sq_sqrt hP_nonneg).symm
      _ ≤ I ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2

/-- **Three-dimensional Minkowski inequality equivalence (`^ (1 / 2 : ℝ)` form)**: for any compact
smooth-boundary domain `Ω ⊆ ℝ³`, `SatisfiesMinkowskiInequality Ω` holds if and only if
`(16 * Real.pi * P(Ω)) ^ (1 / 2 : ℝ) ≤ ∫_{∂Ω} H_{∂Ω} dσ`. -/
theorem satisfiesMinkowskiInequality_three_iff_rpow
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompactSmoothDomain Ω) :
    SatisfiesMinkowskiInequality Ω ↔
      (16 * Real.pi * (TauCeti.perimeter volume ⊤ Ω).toReal) ^ (1 / 2 : ℝ) ≤
        ∫ x, boundaryMeanCurvature Ω x ∂surfaceMeasure (interior Ω) := by
  rw [← Real.sqrt_eq_rpow]
  exact satisfiesMinkowskiInequality_three_iff hΩ

/-- Projection from `SatisfiesMinkowskiInequality Ω` (`n = 3`) to
`Real.sqrt (16 * Real.pi * (TauCeti.perimeter volume ⊤ Ω).toReal) ≤ ∫_{∂Ω} H dσ`. -/
theorem SatisfiesMinkowskiInequality.sqrt_sixteen_pi_mul_perimeter_le
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompactSmoothDomain Ω)
    (hM : SatisfiesMinkowskiInequality Ω) :
    Real.sqrt (16 * Real.pi * (TauCeti.perimeter volume ⊤ Ω).toReal) ≤
      ∫ x, boundaryMeanCurvature Ω x ∂surfaceMeasure (interior Ω) :=
  (satisfiesMinkowskiInequality_three_iff hΩ).mp hM

/-- Projection from `SatisfiesMinkowskiInequality Ω` (`n = 3`) to
`(16 * Real.pi * (TauCeti.perimeter volume ⊤ Ω).toReal) ^ (1 / 2 : ℝ) ≤ ∫_{∂Ω} H dσ`. -/
theorem SatisfiesMinkowskiInequality.rpow_sixteen_pi_mul_perimeter_le
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompactSmoothDomain Ω)
    (hM : SatisfiesMinkowskiInequality Ω) :
    (16 * Real.pi * (TauCeti.perimeter volume ⊤ Ω).toReal) ^ (1 / 2 : ℝ) ≤
      ∫ x, boundaryMeanCurvature Ω x ∂surfaceMeasure (interior Ω) :=
  (satisfiesMinkowskiInequality_three_iff_rpow hΩ).mp hM

end ThreeDimensionalReformulation

/-! ### 3. Base Cases and Hypothesis-Sharpness Counterexamples (under standard Lean axioms) -/

section StandardLeanAxiomsBaseCasesAndSharpness

/-- **Round-ball base case (under standard Lean axioms)**: every closed Euclidean ball
`closedBall c r` (`n ≥ 2`, `r > 0`) satisfies `SatisfiesMinkowskiInequality`. -/
theorem satisfiesMinkowskiInequality_closedBall {n : ℕ} (hn : 2 ≤ n)
    (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    SatisfiesMinkowskiInequality (closedBall c r) := by
  refine satisfiesMinkowskiInequality_def.mpr ⟨?_, (minkowski_equality_closedBall hn c hr).le⟩
  rw [integral_boundaryMeanCurvature_closedBall hn c hr]
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  exact mul_nonneg (mul_nonneg hn1 (pow_nonneg hr.le _)) ENNReal.toReal_nonneg

/-- **Three-dimensional round-ball Minkowski equality (`Real.sqrt` form) (under standard Lean
axioms)**: every closed ball `closedBall c r ⊆ ℝ³` (`r > 0`) achieves exact equality
`Real.sqrt (16 * Real.pi * (TauCeti.perimeter volume ⊤ (closedBall c r)).toReal) = ∫_{∂B} H dσ`. -/
theorem minkowski_three_equality_closedBall (c : EuclideanSpace ℝ (Fin 3)) {r : ℝ}
    (hr : 0 < r) :
    Real.sqrt (16 * Real.pi * (TauCeti.perimeter volume ⊤ (closedBall c r)).toReal) =
      ∫ x, boundaryMeanCurvature (closedBall c r) x
        ∂surfaceMeasure (interior (closedBall c r)) := by
  have hB := isCompactSmoothDomain_closedBall c hr
  have hM := satisfiesMinkowskiInequality_closedBall (by decide : 2 ≤ 3) c hr
  have heq := minkowski_equality_closedBall (by decide : 2 ≤ 3) c hr
  rw [surfaceMeasure_ball_three_real_univ,
    ← IsCompactSmoothDomain.perimeter_toReal_eq_surfaceMeasure_real_univ
      (by decide : 2 ≤ 3) hB] at heq
  have hsq : 16 * Real.pi * (TauCeti.perimeter volume ⊤ (closedBall c r)).toReal =
      (∫ x, boundaryMeanCurvature (closedBall c r) x
        ∂surfaceMeasure (interior (closedBall c r))) ^ 2 := by
    linear_combination heq
  rw [hsq, Real.sqrt_sq hM.integral_boundaryMeanCurvature_nonneg]

/-- **Three-dimensional round-ball Minkowski equality (`^ (1 / 2 : ℝ)` form) (under standard Lean
axioms)**: every closed ball `closedBall c r ⊆ ℝ³` (`r > 0`) achieves exact equality
`(16 * Real.pi * P(closedBall c r)) ^ (1 / 2 : ℝ) = ∫_{∂B} H dσ`. -/
theorem minkowski_three_rpow_equality_closedBall (c : EuclideanSpace ℝ (Fin 3)) {r : ℝ}
    (hr : 0 < r) :
    (16 * Real.pi * (TauCeti.perimeter volume ⊤ (closedBall c r)).toReal) ^ (1 / 2 : ℝ) =
      ∫ x, boundaryMeanCurvature (closedBall c r) x
        ∂surfaceMeasure (interior (closedBall c r)) := by
  rw [← Real.sqrt_eq_rpow]
  exact minkowski_three_equality_closedBall c hr

/-- **Hypothesis-sharpness counterexample (dropping `IsOuterMinimizing`)**: the concentric
spherical shell `closedBall 0 2 \ ball 0 1 ⊆ ℝ³` is a nonempty compact smooth-boundary domain that
fails `SatisfiesMinkowskiInequality` (since `(∫_{∂Ω} H dσ)² = (8 π)² = 64 π² < 320 π² = 16 π P(Ω)`),
proving that `IsOuterMinimizing` cannot be omitted in Huisken's Minkowski inequality. -/
theorem not_satisfiesMinkowskiInequality_annulus_three :
    ¬ SatisfiesMinkowskiInequality
        (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 \ ball 0 1) := by
  intro hM
  have hle := hM.pow_le_integral_boundaryMeanCurvature_pow
  have hlt := minkowski_strict_lt_annulus_three
  rw [surfaceMeasure_ball_three_real_univ] at hle hlt
  norm_num at hle
  linarith

/-- Explicit reversal of the three-dimensional Minkowski inequality on the non-outer-minimizing
spherical shell `closedBall 0 2 \ ball 0 1 ⊆ ℝ³`:
`∫_{∂Ω} H dσ < Real.sqrt (16 * Real.pi * (TauCeti.perimeter volume ⊤ Ω).toReal)`. -/
theorem integral_boundaryMeanCurvature_lt_sqrt_annulus_three :
    ∫ x, boundaryMeanCurvature (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 \ ball 0 1) x
        ∂surfaceMeasure
          (interior (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 \ ball 0 1)) <
      Real.sqrt (16 * Real.pi *
        (TauCeti.perimeter volume ⊤
          (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 \ ball 0 1)).toReal) := by
  by_contra hge
  push Not at hge
  exact not_satisfiesMinkowskiInequality_annulus_three
    ((satisfiesMinkowskiInequality_three_iff
      (isCompactSmoothDomain_annulus 0 zero_lt_one one_lt_two)).mpr hge)

/-- Non-vacuity and sharpness witness in `ℝ³`: there exists a nonempty compact smooth-boundary
domain that fails `IsOuterMinimizing` and violates `SatisfiesMinkowskiInequality`. -/
theorem exists_isCompactSmoothDomain_not_satisfiesMinkowskiInequality :
    ∃ Ω : Set (EuclideanSpace ℝ (Fin 3)),
      Ω.Nonempty ∧ IsCompactSmoothDomain Ω ∧ ¬ IsOuterMinimizing Ω ∧
        ¬ SatisfiesMinkowskiInequality Ω :=
  ⟨closedBall 0 2 \ ball 0 1,
    annulus_nonempty (by decide) 0 zero_lt_one one_lt_two,
    isCompactSmoothDomain_annulus 0 zero_lt_one one_lt_two,
    not_isOuterMinimizing_annulus (by decide : 2 ≤ 3) 0 zero_lt_one one_lt_two,
    not_satisfiesMinkowskiInequality_annulus_three⟩

private theorem disjoint_unitClosedBalls_of_two_lt_dist {n : ℕ}
    {c₁ c₂ : EuclideanSpace ℝ (Fin n)} (hdist : 2 < dist c₁ c₂) :
    Disjoint (closedBall c₁ 1) (closedBall c₂ 1) := by
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  have h1 : dist c₁ x ≤ 1 := by simpa [dist_comm] using mem_closedBall.mp hx₁
  have h2 : dist x c₂ ≤ 1 := mem_closedBall.mp hx₂
  linarith [dist_triangle c₁ x c₂]

/-- No union of two separated unit closed balls (`2 < dist c₁ c₂`) equals a single closed ball
`closedBall c r`, since `closedBall c r` is convex whereas the midpoint of `c₁` and `c₂` lies
outside `closedBall c₁ 1 ∪ closedBall c₂ 1`. -/
theorem disjoint_unitClosedBalls_ne_closedBall {n : ℕ} {c₁ c₂ : EuclideanSpace ℝ (Fin n)}
    (hdist : 2 < dist c₁ c₂) (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    closedBall c₁ 1 ∪ closedBall c₂ 1 ≠ closedBall c r := by
  intro heq
  have hc₁ : c₁ ∈ closedBall c r := heq ▸ Or.inl (mem_closedBall_self zero_le_one)
  have hc₂ : c₂ ∈ closedBall c r := heq ▸ Or.inr (mem_closedBall_self zero_le_one)
  let m : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • c₁ + (1 / 2 : ℝ) • c₂
  have hm_mem : m ∈ closedBall c₁ 1 ∪ closedBall c₂ 1 := by
    rw [heq]
    exact convex_closedBall c r hc₁ hc₂ (by positivity) (by positivity) (by ring)
  rcases hm_mem with hm₁ | hm₂
  · have hle : ‖m - c₁‖ ≤ 1 := by simpa [dist_eq_norm] using mem_closedBall.mp hm₁
    have hsub : m - c₁ = (1 / 2 : ℝ) • (c₂ - c₁) := by
      simp only [m]
      module
    rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm, dist_comm] at hle
    linarith
  · have hle : ‖m - c₂‖ ≤ 1 := by simpa [dist_eq_norm] using mem_closedBall.mp hm₂
    have hsub : m - c₂ = (1 / 2 : ℝ) • (c₁ - c₂) := by
      simp only [m]
      module
    rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm] at hle
    linarith

/-- Any two separated unit closed balls `closedBall c₁ 1 ∪ closedBall c₂ 1 ⊆ ℝ³` (`2 < dist c₁ c₂`)
have perimeter `8 π` and boundary mean-curvature integral `16 π`. -/
theorem perimeter_and_integral_disjoint_unitClosedBalls_three
    {c₁ c₂ : EuclideanSpace ℝ (Fin 3)} (hdist : 2 < dist c₁ c₂) :
    (TauCeti.perimeter volume ⊤ (closedBall c₁ 1 ∪ closedBall c₂ 1)).toReal = 8 * Real.pi ∧
      ∫ x, boundaryMeanCurvature (closedBall c₁ 1 ∪ closedBall c₂ 1) x
        ∂surfaceMeasure (interior (closedBall c₁ 1 ∪ closedBall c₂ 1)) = 16 * Real.pi := by
  have hdisj := disjoint_unitClosedBalls_of_two_lt_dist hdist
  have hB₁ := isCompactSmoothDomain_closedBall c₁ zero_lt_one
  have hB₂ := isCompactSmoothDomain_closedBall c₂ zero_lt_one
  have hU := hB₁.union_of_disjoint hB₂ hdisj
  refine ⟨?_, ?_⟩
  · rw [IsCompactSmoothDomain.perimeter_toReal_eq_surfaceMeasure_real_univ
        (by decide : 2 ≤ 3) hU,
      Measure.real_def,
      IsCompactSmoothDomain.surfaceMeasure_interior_union_of_disjoint hB₁ hB₂ hdisj, add_apply,
      ENNReal.toReal_add
        (surfaceMeasure_lt_top (by decide : 2 ≤ 3) hB₁.isSmoothBoundedDomain_interior).ne
        (surfaceMeasure_lt_top (by decide : 2 ≤ 3) hB₂.isSmoothBoundedDomain_interior).ne,
      ← Measure.real_def, ← Measure.real_def,
      interior_closedBall_eq_ball (by decide) c₁ zero_lt_one,
      interior_closedBall_eq_ball (by decide) c₂ zero_lt_one,
      surfaceMeasure_ball_real_univ (by decide : 2 ≤ 3) c₁ zero_lt_one,
      surfaceMeasure_ball_real_univ (by decide : 2 ≤ 3) c₂ zero_lt_one,
      surfaceMeasure_ball_three_real_univ]
    ring
  · rw [IsCompactSmoothDomain.integral_boundaryMeanCurvature_union_of_disjoint
        (by decide : 2 ≤ 3) hB₁ hB₂ hdisj,
      integral_boundaryMeanCurvature_closedBall (by decide : 2 ≤ 3) c₁ zero_lt_one,
      integral_boundaryMeanCurvature_closedBall (by decide : 2 ≤ 3) c₂ zero_lt_one,
      surfaceMeasure_ball_three_real_univ]
    ring

/-- **Non-ball positive witness (under standard Lean axioms)**: the union
`closedBall c₁ 1 ∪ closedBall c₂ 1 ⊆ ℝ³` of any two separated unit balls (`2 < dist c₁ c₂`)
satisfies `SatisfiesMinkowskiInequality`. -/
theorem satisfiesMinkowskiInequality_disjoint_unitClosedBalls_three
    {c₁ c₂ : EuclideanSpace ℝ (Fin 3)} (hdist : 2 < dist c₁ c₂) :
    SatisfiesMinkowskiInequality (closedBall c₁ 1 ∪ closedBall c₂ 1) := by
  have hdisj := disjoint_unitClosedBalls_of_two_lt_dist hdist
  have hU := (isCompactSmoothDomain_closedBall c₁ zero_lt_one).union_of_disjoint
    (isCompactSmoothDomain_closedBall c₂ zero_lt_one) hdisj
  obtain ⟨hP, hI⟩ := perimeter_and_integral_disjoint_unitClosedBalls_three hdist
  rw [satisfiesMinkowskiInequality_three_iff hU, hP, hI]
  have hle_sq : 16 * Real.pi * (8 * Real.pi) ≤ (16 * Real.pi) ^ 2 := by nlinarith [Real.pi_pos]
  calc Real.sqrt (16 * Real.pi * (8 * Real.pi))
      ≤ Real.sqrt ((16 * Real.pi) ^ 2) := Real.sqrt_le_sqrt hle_sq
    _ = 16 * Real.pi := Real.sqrt_sq (by positivity)

/-- **Strict-inequality witness in `ℝ³`**: for any two separated unit balls
`closedBall c₁ 1 ∪ closedBall c₂ 1 ⊆ ℝ³` (`2 < dist c₁ c₂`), the Minkowski inequality is strict:
`Real.sqrt (16 * Real.pi * P(Ω)) = 8 √2 π < 16 π = ∫_{∂Ω} H dσ`. -/
theorem minkowski_strict_lt_disjoint_unitClosedBalls_three
    {c₁ c₂ : EuclideanSpace ℝ (Fin 3)} (hdist : 2 < dist c₁ c₂) :
    Real.sqrt (16 * Real.pi *
        (TauCeti.perimeter volume ⊤ (closedBall c₁ 1 ∪ closedBall c₂ 1)).toReal) <
      ∫ x, boundaryMeanCurvature (closedBall c₁ 1 ∪ closedBall c₂ 1) x
        ∂surfaceMeasure (interior (closedBall c₁ 1 ∪ closedBall c₂ 1)) := by
  obtain ⟨hP, hI⟩ := perimeter_and_integral_disjoint_unitClosedBalls_three hdist
  rw [hP, hI]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlt_sq : 16 * Real.pi * (8 * Real.pi) < (16 * Real.pi) ^ 2 := by
    nlinarith [sq_pos_of_pos hpi]
  calc Real.sqrt (16 * Real.pi * (8 * Real.pi))
      < Real.sqrt ((16 * Real.pi) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hlt_sq
    _ = 16 * Real.pi := Real.sqrt_sq (by positivity)

/-- Concrete strict-inequality witness on `Ω = closedBall 0 1 ∪ closedBall (4 • e₀) 1 ⊆ ℝ³`:
`16 π P(Ω) = 128 π² < 256 π² = (∫_{∂Ω} H dσ)²`, so `Ω` is a compact smooth-boundary domain
satisfying `SatisfiesMinkowskiInequality` strictly and is not equal to any round ball. -/
theorem minkowski_strict_lt_two_balls_three :
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let Ω : Set (EuclideanSpace ℝ (Fin 3)) := closedBall 0 1 ∪ closedBall ((4 : ℝ) • e₀) 1
    IsCompactSmoothDomain Ω ∧
      SatisfiesMinkowskiInequality Ω ∧
      16 * Real.pi * (TauCeti.perimeter volume ⊤ Ω).toReal = 128 * Real.pi ^ 2 ∧
      (∫ x, boundaryMeanCurvature Ω x ∂surfaceMeasure (interior Ω)) ^ 2 = 256 * Real.pi ^ 2 ∧
      Real.sqrt (16 * Real.pi * (TauCeti.perimeter volume ⊤ Ω).toReal) <
        ∫ x, boundaryMeanCurvature Ω x ∂surfaceMeasure (interior Ω) ∧
      ∀ (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ), Ω ≠ closedBall c r := by
  dsimp only
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have hdist : 2 < dist (0 : EuclideanSpace ℝ (Fin 3)) ((4 : ℝ) • e₀) := by
    rw [dist_zero_left, norm_smul, Real.norm_of_nonneg (by positivity)]
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    rw [he₀]
    norm_num
  have hdisj := disjoint_unitClosedBalls_of_two_lt_dist hdist
  obtain ⟨hP, hI⟩ := perimeter_and_integral_disjoint_unitClosedBalls_three hdist
  refine ⟨(isCompactSmoothDomain_closedBall 0 zero_lt_one).union_of_disjoint
      (isCompactSmoothDomain_closedBall _ zero_lt_one) hdisj,
    satisfiesMinkowskiInequality_disjoint_unitClosedBalls_three hdist,
    by rw [hP]; ring, by rw [hI]; ring,
    minkowski_strict_lt_disjoint_unitClosedBalls_three hdist,
    disjoint_unitClosedBalls_ne_closedBall hdist⟩

/-- For `n ≥ 3`, the empty set vacuously satisfies `SatisfiesMinkowskiInequality` (since both sides
vanish because `n - 2 ≥ 1` and `n - 1 ≥ 2`). -/
theorem satisfiesMinkowskiInequality_empty {n : ℕ} (hn : 3 ≤ n) :
    SatisfiesMinkowskiInequality (∅ : Set (EuclideanSpace ℝ (Fin n))) := by
  have hsm0 : surfaceMeasure (interior (∅ : Set (EuclideanSpace ℝ (Fin n)))) = 0 := by
    rw [interior_empty, surfaceMeasure_def, frontier_empty, Measure.restrict_empty]
  rw [satisfiesMinkowskiInequality_def, hsm0]
  simp [zero_pow (by omega : n - 2 ≠ 0), zero_pow (by omega : n - 1 ≠ 0)]

/-- **Sharpness of `Ω.Nonempty` in round-ball equality rigidity (`n ≥ 3`)**: the empty set is a
compact smooth-boundary outer-minimizing domain achieving Minkowski equality `0 = 0`, yet is not
equal to `closedBall c r` for any `c` and `r > 0`. -/
theorem minkowski_equality_empty {n : ℕ} (hn : 3 ≤ n) :
    ((n : ℝ) - 1) ^ (n - 1) *
        (surfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).real univ *
        ((surfaceMeasure (interior (∅ : Set (EuclideanSpace ℝ (Fin n))))).real univ) ^ (n - 2) =
      (∫ x, boundaryMeanCurvature (∅ : Set (EuclideanSpace ℝ (Fin n))) x
        ∂surfaceMeasure (interior (∅ : Set (EuclideanSpace ℝ (Fin n))))) ^ (n - 1) := by
  have hsm0 : surfaceMeasure (interior (∅ : Set (EuclideanSpace ℝ (Fin n)))) = 0 := by
    rw [interior_empty, surfaceMeasure_def, frontier_empty, Measure.restrict_empty]
  rw [hsm0]
  simp [zero_pow (by omega : n - 2 ≠ 0), zero_pow (by omega : n - 1 ≠ 0)]

/-- The empty set is never equal to `closedBall c r` for `r > 0`. -/
theorem not_exists_closedBall_pos_eq_empty {n : ℕ} :
    ¬ ∃ (c : EuclideanSpace ℝ (Fin n)) (r : ℝ),
        0 < r ∧ (∅ : Set (EuclideanSpace ℝ (Fin n))) = closedBall c r := by
  rintro ⟨c, r, hr, heq⟩
  exact notMem_empty c (heq.symm ▸ mem_closedBall_self hr.le)

/-- **Sharpness of `3 ≤ n` on `∅` at `n = 2`**: in `ℝ²`, `∅` is a compact smooth-boundary
outer-minimizing domain (`isCompactSmoothDomain_empty`, `isOuterMinimizing_empty`), yet fails
`SatisfiesMinkowskiInequality` because `|∂∅| ^ (2 - 2) = 0 ^ 0 = 1` gives LHS `|S¹| > 0` while
`∫_{∂∅} H dσ = 0`. -/
theorem not_satisfiesMinkowskiInequality_empty_two :
    ¬ SatisfiesMinkowskiInequality (∅ : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hM
  have hsm0 : surfaceMeasure (interior (∅ : Set (EuclideanSpace ℝ (Fin 2)))) = 0 := by
    rw [interior_empty, surfaceMeasure_def, frontier_empty, Measure.restrict_empty]
  have hle := hM.pow_le_integral_boundaryMeanCurvature_pow
  rw [hsm0] at hle
  simp only [Nat.sub_self, pow_zero, mul_one, integral_zero_measure] at hle
  have hball_eq : surfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) =
      surfaceMeasure (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    rw [← interior_closedBall_eq_ball (by decide) 0 zero_lt_one,
      (isCompactSmoothDomain_closedBall 0 zero_lt_one).surfaceMeasure_interior]
  have hpos : 0 < (surfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).real univ := by
    simpa [Measure.real_def, hball_eq] using
      surfaceMeasure_closedBall_toReal_pos (by decide : 2 ≤ 2) 0 zero_lt_one
  norm_num at hle
  linarith

/-- **Compiled non-degenerate joint-hypothesis witness (under standard Lean axioms)**: in `ℝ³`,
the unit closed ball `closedBall 0 1` jointly satisfies `3 ≤ 3`, `Ω.Nonempty`,
`IsCompactSmoothDomain Ω`, `IsOuterMinimizing Ω`, `SatisfiesMinkowskiInequality Ω`, and exact
equality in `agostinianiFogagnoloMazzieri_minkowski_eq_iff_closedBall`. -/
theorem exists_nonempty_isCompactSmoothDomain_isOuterMinimizing_minkowski_equality :
    ∃ Ω : Set (EuclideanSpace ℝ (Fin 3)),
      Ω.Nonempty ∧ IsCompactSmoothDomain Ω ∧ IsOuterMinimizing Ω ∧
        SatisfiesMinkowskiInequality Ω ∧
        (((3 : ℕ) : ℝ) - 1) ^ (3 - 1) *
            (surfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)).real univ *
            ((surfaceMeasure (interior Ω)).real univ) ^ (3 - 2) =
          (∫ x, boundaryMeanCurvature Ω x ∂surfaceMeasure (interior Ω)) ^ (3 - 1) ∧
        ∃ (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ), 0 < r ∧ Ω = closedBall c r :=
  ⟨closedBall 0 1, nonempty_closedBall.mpr zero_le_one,
    isCompactSmoothDomain_closedBall 0 zero_lt_one,
    isOuterMinimizing_closedBall 0 1,
    satisfiesMinkowskiInequality_closedBall (by decide : 2 ≤ 3) 0 zero_lt_one,
    minkowski_equality_closedBall (by decide : 2 ≤ 3) 0 zero_lt_one,
    ⟨0, 1, zero_lt_one, rfl⟩⟩

private theorem integral_boundaryMeanCurvature_nonneg_of_isOuterMinimizing {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω)
    (hOM : IsOuterMinimizing Ω) :
    0 ≤ ∫ x, boundaryMeanCurvature Ω x ∂surfaceMeasure (interior Ω) := by
  have hmc : IsMeanConvex Ω := hΩ.isMeanConvex_of_isOuterMinimizing hn hOM
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx
  exact (isMeanConvex_iff.mp hmc) x (hΩ.frontier_interior ▸ hx)

private theorem exists_nonempty_nonball_outerMinimizing_three :
    ∃ Ω : Set (EuclideanSpace ℝ (Fin 3)),
      IsCompactSmoothDomain Ω ∧ IsOuterMinimizing Ω ∧ Ω.Nonempty ∧
        ¬ ∃ (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ), 0 < r ∧ Ω = closedBall c r := by
  let E : Set (EuclideanSpace ℝ (Fin 3)) :=
    {x | (x 0 / 2) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 ≤ 1}
  let φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ (x 0 / 2) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 - 1
  let U : Set (EuclideanSpace ℝ (Fin 3)) := {x | φ x < 0}
  have hφ_cd : ContDiff ℝ ∞ φ := by
    have h0 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) :=
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
    have h1 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) :=
      (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
    have h2 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) :=
      (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
    exact ((((h0.div_const 2).pow 2).add (h1.pow 2)).add (h2.pow 2)).sub contDiff_const
  have hU_open : IsOpen U := isOpen_lt hφ_cd.continuous continuous_const
  have hU_bdd : Bornology.IsBounded U := by
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨2, fun x hx ↦ ?_⟩
    rw [mem_closedBall, dist_zero_right]
    have hx' : (x 0 / 2) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 < 1 := sub_lt_zero.mp hx
    have hsq : ‖x‖ ^ 2 ≤ 4 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith
    nlinarith [norm_nonneg x]
  have hgrad_ne : ∀ x, φ x = 0 → gradient φ x ≠ 0 := by
    intro x hx0 hgrad0
    have hf := hasGradientAt_iff_hasFDerivAt.mp
      ((hφ_cd.differentiable (by simp) x).hasGradientAt)
    have hline : HasDerivAt (fun t : ℝ ↦ t • x) x (1 : ℝ) := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
    have hder : HasDerivAt (fun t : ℝ ↦ φ (t • x)) (⟪gradient φ x, x⟫_ℝ) (1 : ℝ) := by
      have hf' : HasFDerivAt φ (InnerProductSpace.toDual ℝ _ (gradient φ x)) ((1 : ℝ) • x) := by
        simpa [one_smul] using hf
      have hc := hf'.comp_hasDerivAt (1 : ℝ) hline
      change HasDerivAt (fun t : ℝ ↦ φ (t • x))
        (InnerProductSpace.toDual ℝ _ (gradient φ x) x) (1 : ℝ) at hc
      rwa [InnerProductSpace.toDual_apply_apply] at hc
    have hder2 : HasDerivAt (fun t : ℝ ↦ φ (t • x))
        (2 * ((x 0 / 2) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2)) (1 : ℝ) := by
      have heq : (fun t : ℝ ↦ φ (t • x)) =
          fun t : ℝ ↦ t ^ 2 * ((x 0 / 2) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) - 1 := by
        ext t
        simp only [φ, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [heq]
      have hd := ((hasDerivAt_pow 2 (1 : ℝ)).mul_const
        ((x 0 / 2) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2)).sub_const 1
      simpa using hd
    have heq_val := hder.unique hder2
    rw [hgrad0, inner_zero_left] at heq_val
    have hx1 : (x 0 / 2) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 = 1 := sub_eq_zero.mp hx0
    linarith
  have hU_smooth : IsSmoothBoundedDomain U := by
    refine isSmoothBoundedDomain_iff.mpr ⟨hU_open, hU_bdd, fun x hx ↦ ?_⟩
    have hx0 : φ x = 0 := by
      have hle : φ x ≤ 0 := by
        have hsub : closure U ⊆ {y | φ y ≤ 0} :=
          closure_minimal (fun y (hy : φ y < 0) ↦ hy.le)
            (isClosed_le hφ_cd.continuous continuous_const)
        exact hsub hx.1
      have hge : 0 ≤ φ x := by
        by_contra hlt
        push Not at hlt
        exact hx.2 (by rwa [hU_open.interior_eq])
      linarith
    exact ⟨univ, φ, isOpen_univ, mem_univ x, hφ_cd, hx0, hgrad_ne x hx0, by simp [U]⟩
  have hcl_eq : closure U = E := by
    refine Subset.antisymm
      (closure_minimal (fun y (hy : φ y < 0) ↦ by
        change (y 0 / 2) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 ≤ 1
        dsimp only [φ] at hy
        linarith)
        (isClosed_le (by
          have h0 : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) :=
            (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
          have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) :=
            (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
          have h2 : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) :=
            (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
          exact (((h0.div_const 2).pow 2).add (h1.pow 2)).add (h2.pow 2)) continuous_const))
      fun x hx ↦ ?_
    rw [Metric.mem_closure_iff]
    intro ε hε
    let t : ℝ := max (1 - ε / (2 * (‖x‖ + 1))) 0
    have ht0 : 0 ≤ t := le_max_right _ _
    have ht1 : t < 1 := max_lt (by
      have hpos : 0 < ε / (2 * (‖x‖ + 1)) := by positivity
      linarith) zero_lt_one
    refine ⟨t • x, ?_, ?_⟩
    · change (t * x 0 / 2) ^ 2 + (t * x 1) ^ 2 + (t * x 2) ^ 2 - 1 < 0
      have hx' : (x 0 / 2) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 ≤ 1 := hx
      have ht_sq : t ^ 2 < 1 := by nlinarith
      have hsum_nn : 0 ≤ (x 0 / 2) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by positivity
      have heq : (t * x 0 / 2) ^ 2 + (t * x 1) ^ 2 + (t * x 2) ^ 2 =
          t ^ 2 * ((x 0 / 2) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) := by ring
      rw [heq]
      nlinarith [hsum_nn]
    · rw [dist_eq_norm, show x - t • x = (1 - t) • x by module, norm_smul,
        Real.norm_of_nonneg (by linarith)]
      have h1t : 1 - t ≤ ε / (2 * (‖x‖ + 1)) := by
        have := le_max_left (1 - ε / (2 * (‖x‖ + 1))) (0 : ℝ)
        linarith
      calc (1 - t) * ‖x‖ ≤ (ε / (2 * (‖x‖ + 1))) * ‖x‖ :=
            mul_le_mul_of_nonneg_right h1t (norm_nonneg x)
        _ < (ε / (2 * (‖x‖ + 1))) * (2 * (‖x‖ + 1)) :=
            mul_lt_mul_of_pos_left (by linarith [norm_nonneg x]) (by positivity)
        _ = ε := div_mul_cancel₀ ε (by positivity)
  have hE_csd : IsCompactSmoothDomain E :=
    hcl_eq ▸ IsCompactSmoothDomain.of_isSmoothBoundedDomain hU_smooth
  have hE_conv : Convex ℝ E := by
    intro x hx y hy a b ha hb hab
    change ((a * x 0 + b * y 0) / 2) ^ 2 + (a * x 1 + b * y 1) ^ 2 + (a * x 2 + b * y 2) ^ 2 ≤ 1
    have hx' : (x 0 / 2) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 ≤ 1 := hx
    have hy' : (y 0 / 2) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 ≤ 1 := hy
    have hdiff : ((a * x 0 + b * y 0) / 2) ^ 2 + (a * x 1 + b * y 1) ^ 2 +
          (a * x 2 + b * y 2) ^ 2 =
        a * ((x 0 / 2) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) +
          b * ((y 0 / 2) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2) -
          a * b * (((x 0 - y 0) / 2) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2) := by
      have ha1 : a = 1 - b := by linarith
      rw [ha1]
      ring
    rw [hdiff]
    have hrem : 0 ≤ a * b * (((x 0 - y 0) / 2) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2) := by
      positivity
    nlinarith
  have hE_ne : E.Nonempty := ⟨0, by simp [E]⟩
  have hE_nb : ¬ ∃ (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ), 0 < r ∧ E = closedBall c r := by
    rintro ⟨c, r, _, heq⟩
    let p : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 2
    let q : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (-2)
    have hp : p ∈ closedBall c r := heq ▸ by
      change (p 0 / 2) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 ≤ 1
      simp [p]
    have hq : q ∈ closedBall c r := heq ▸ by
      change (q 0 / 2) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 ≤ 1
      simp [q]
    have hpq : dist p q = 4 := by
      rw [dist_eq_norm, show p - q = EuclideanSpace.single (0 : Fin 3) (4 : ℝ) by
        ext i; fin_cases i <;> simp [p, q]; norm_num]
      simp
    have hr2 : 2 ≤ r := by
      have h1 := mem_closedBall.mp hp
      have h2 := mem_closedBall.mp hq
      have htri := dist_triangle p c q
      rw [dist_comm c q] at htri
      linarith
    let s : ℝ := if 0 ≤ c 1 then 2 else -2
    let w : EuclideanSpace ℝ (Fin 3) := c + EuclideanSpace.single 1 s
    have hw_ball : w ∈ closedBall c r := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      have hnorm : ‖EuclideanSpace.single (1 : Fin 3) s‖ = |s| := by simp
      have hs : |s| = 2 := by dsimp only [s]; split_ifs <;> norm_num
      linarith
    have hw_E : w ∈ E := heq.symm ▸ hw_ball
    have hw1 : |w 1| ≥ 2 := by
      have hw1_eq : w 1 = c 1 + s := by simp [w]
      rw [hw1_eq]
      dsimp only [s]
      split_ifs with hc1
      · rw [abs_of_nonneg (by linarith)]; linarith
      · push Not at hc1
        rw [abs_of_neg (by linarith)]; linarith
    have hw_sq : (w 1) ^ 2 ≥ 4 := by
      have := sq_le_sq.mpr (show |(2 : ℝ)| ≤ |w 1| by simpa using hw1)
      linarith
    have hw' : (w 0 / 2) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 ≤ 1 := hw_E
    nlinarith [sq_nonneg (w 0 / 2), sq_nonneg (w 2)]
  exact ⟨E, hE_csd, hE_csd.isOuterMinimizing_of_convex hE_conv, hE_ne, hE_nb⟩

end StandardLeanAxiomsBaseCasesAndSharpness

/-! ### 4. Standard `@[megatheorem_corollary]` Consequences -/

section MegatheoremCorollaries

/-- **Huisken's Minkowski Inequality for Outer-Minimizing Smooth Domains**
(Huisken; Agostiniani–Fogagnolo–Mazzieri 2022, Arch. Ration. Mech. Anal. 244(1), 51–85,
Theorem 1.1 & Corollary 1.3, DOI: `10.1007/s00205-022-01756-6`): every compact smooth-boundary
outer-minimizing domain `Ω ⊆ ℝⁿ` (`n ≥ 3`) satisfies `SatisfiesMinkowskiInequality Ω`, deduced from
`PaperLib.SmoothBoundary.agostinianiFogagnoloMazzieri_minkowski_strict_of_ne_closedBall` together
with outer-minimizing mean convexity, round-ball calibration, and the empty-set case. -/
@[megatheorem_corollary]
theorem agostinianiFogagnoloMazzieri_minkowski_inequality
    {n : ℕ} (hn : 3 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsCompactSmoothDomain Ω) (hOM : IsOuterMinimizing Ω) :
    SatisfiesMinkowskiInequality Ω := by
  by_cases hne : Ω.Nonempty
  · by_cases hball : ∃ (c : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r ∧ Ω = closedBall c r
    · rcases hball with ⟨c, r, hr, rfl⟩
      exact satisfiesMinkowskiInequality_closedBall (by omega) c hr
    · exact satisfiesMinkowskiInequality_def.mpr
        ⟨integral_boundaryMeanCurvature_nonneg_of_isOuterMinimizing (by omega) hΩ hOM,
          (PaperLib.SmoothBoundary.agostinianiFogagnoloMazzieri_minkowski_strict_of_ne_closedBall
            hn hΩ hOM hne hball).le⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact satisfiesMinkowskiInequality_empty hn

/-- **Round-Ball Equality Rigidity in Huisken's Minkowski Inequality**
(Agostiniani–Fogagnolo–Mazzieri 2022, Arch. Ration. Mech. Anal. 244(1), 51–85,
Theorem 1.1 & Corollary 1.3, DOI: `10.1007/s00205-022-01756-6`): for any nonempty compact
smooth-boundary outer-minimizing domain `Ω ⊆ ℝⁿ` (`n ≥ 3`), equality holds in the Euclidean
Minkowski inequality
`((n : ℝ) - 1) ^ (n - 1) * |S^{n-1}| * |∂Ω| ^ (n - 2) = (∫_{∂Ω} H_{∂Ω} dσ) ^ (n - 1)` if and only
if `Ω = closedBall c r` for some center `c ∈ ℝⁿ` and radius `r > 0`, deduced from
`PaperLib.SmoothBoundary.agostinianiFogagnoloMazzieri_minkowski_strict_of_ne_closedBall` and
round-ball calibration. -/
@[megatheorem_corollary]
theorem agostinianiFogagnoloMazzieri_minkowski_eq_iff_closedBall
    {n : ℕ} (hn : 3 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsCompactSmoothDomain Ω) (hOM : IsOuterMinimizing Ω) (hne : Ω.Nonempty) :
    ((n : ℝ) - 1) ^ (n - 1) *
        (surfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).real univ *
        ((surfaceMeasure (interior Ω)).real univ) ^ (n - 2) =
      (∫ x, boundaryMeanCurvature Ω x ∂surfaceMeasure (interior Ω)) ^ (n - 1) ↔
      ∃ (c : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r ∧ Ω = closedBall c r := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · by_contra hnb
    exact (PaperLib.SmoothBoundary.agostinianiFogagnoloMazzieri_minkowski_strict_of_ne_closedBall
      hn hΩ hOM hne hnb).ne heq
  · rintro ⟨c, r, hr, rfl⟩
    exact minkowski_equality_closedBall (by omega) c hr

/-- **Three-Dimensional Huisken–Minkowski Inequality (`Real.sqrt` form)**: for every compact
smooth-boundary outer-minimizing domain `Ω ⊆ ℝ³`,
`Real.sqrt (16 * Real.pi * P(Ω)) ≤ ∫_{∂Ω} H_{∂Ω} dσ`. -/
@[megatheorem_corollary]
theorem huisken_minkowski_three {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsCompactSmoothDomain Ω) (hOM : IsOuterMinimizing Ω) :
    Real.sqrt (16 * Real.pi * (TauCeti.perimeter volume ⊤ Ω).toReal) ≤
      ∫ x, boundaryMeanCurvature Ω x ∂surfaceMeasure (interior Ω) :=
  (agostinianiFogagnoloMazzieri_minkowski_inequality (by decide : 3 ≤ 3) hΩ hOM)
    |>.sqrt_sixteen_pi_mul_perimeter_le hΩ

/-- **Three-Dimensional Huisken–Minkowski Inequality (`^ (1 / 2 : ℝ)` form)**: for every compact
smooth-boundary outer-minimizing domain `Ω ⊆ ℝ³`,
`(16 * Real.pi * P(Ω)) ^ (1 / 2 : ℝ) ≤ ∫_{∂Ω} H_{∂Ω} dσ`. -/
@[megatheorem_corollary]
theorem huisken_minkowski_three_rpow {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsCompactSmoothDomain Ω) (hOM : IsOuterMinimizing Ω) :
    (16 * Real.pi * (TauCeti.perimeter volume ⊤ Ω).toReal) ^ (1 / 2 : ℝ) ≤
      ∫ x, boundaryMeanCurvature Ω x ∂surfaceMeasure (interior Ω) :=
  (agostinianiFogagnoloMazzieri_minkowski_inequality (by decide : 3 ≤ 3) hΩ hOM)
    |>.rpow_sixteen_pi_mul_perimeter_le hΩ

/-- **Three-Dimensional Huisken–Minkowski Equality Rigidity (`Real.sqrt` form)**: for every nonempty
compact smooth-boundary outer-minimizing domain `Ω ⊆ ℝ³`,
`Real.sqrt (16 * Real.pi * P(Ω)) = ∫_{∂Ω} H_{∂Ω} dσ` holds if and only if `Ω` is a positive-radius
closed ball `closedBall c r`. -/
@[megatheorem_corollary]
theorem huisken_minkowski_three_eq_iff_closedBall {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsCompactSmoothDomain Ω) (hOM : IsOuterMinimizing Ω) (hne : Ω.Nonempty) :
    Real.sqrt (16 * Real.pi * (TauCeti.perimeter volume ⊤ Ω).toReal) =
        ∫ x, boundaryMeanCurvature Ω x ∂surfaceMeasure (interior Ω) ↔
      ∃ (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ), 0 < r ∧ Ω = closedBall c r := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have hP_nonneg : 0 ≤ 16 * Real.pi * (TauCeti.perimeter volume ⊤ Ω).toReal := by positivity
    have hsq : 16 * Real.pi * (TauCeti.perimeter volume ⊤ Ω).toReal =
        (∫ x, boundaryMeanCurvature Ω x ∂surfaceMeasure (interior Ω)) ^ 2 := by
      rw [← heq, Real.sq_sqrt hP_nonneg]
    refine (agostinianiFogagnoloMazzieri_minkowski_eq_iff_closedBall
      (by decide : 3 ≤ 3) hΩ hOM hne).mp ?_
    rw [surfaceMeasure_ball_three_real_univ,
      ← IsCompactSmoothDomain.perimeter_toReal_eq_surfaceMeasure_real_univ
        (by decide : 2 ≤ 3) hΩ]
    linear_combination hsq
  · rintro ⟨c, r, hr, rfl⟩
    exact minkowski_three_equality_closedBall c hr

/-- **Three-Dimensional Huisken–Minkowski Equality Rigidity (`^ (1 / 2 : ℝ)` form)**: for every
nonempty compact smooth-boundary outer-minimizing domain `Ω ⊆ ℝ³`,
`(16 * Real.pi * P(Ω)) ^ (1 / 2 : ℝ) = ∫_{∂Ω} H_{∂Ω} dσ` holds if and only if `Ω` is a
positive-radius closed ball `closedBall c r`. -/
@[megatheorem_corollary]
theorem huisken_minkowski_three_rpow_eq_iff_closedBall {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsCompactSmoothDomain Ω) (hOM : IsOuterMinimizing Ω) (hne : Ω.Nonempty) :
    (16 * Real.pi * (TauCeti.perimeter volume ⊤ Ω).toReal) ^ (1 / 2 : ℝ) =
        ∫ x, boundaryMeanCurvature Ω x ∂surfaceMeasure (interior Ω) ↔
      ∃ (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ), 0 < r ∧ Ω = closedBall c r := by
  rw [← Real.sqrt_eq_rpow]
  exact huisken_minkowski_three_eq_iff_closedBall hΩ hOM hne

/-- **Classical Minkowski Inequality for Convex Smooth Domains (`n ≥ 3`)**: every convex compact
smooth-boundary domain `Ω ⊆ ℝⁿ` (`n ≥ 3`) satisfies `SatisfiesMinkowskiInequality Ω`. -/
@[megatheorem_corollary]
theorem minkowski_inequality_of_convex {n : ℕ} (hn : 3 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω) (hconv : Convex ℝ Ω) :
    SatisfiesMinkowskiInequality Ω :=
  agostinianiFogagnoloMazzieri_minkowski_inequality hn hΩ (hΩ.isOuterMinimizing_of_convex hconv)

/-- **Classical Minkowski Equality Rigidity for Convex Smooth Domains (`n ≥ 3`)**: a nonempty convex
compact smooth-boundary domain `Ω ⊆ ℝⁿ` (`n ≥ 3`) achieves equality in Minkowski's inequality if
and only if `Ω` is a positive-radius closed ball `closedBall c r`. -/
@[megatheorem_corollary]
theorem minkowski_eq_iff_closedBall_of_convex {n : ℕ} (hn : 3 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω) (hconv : Convex ℝ Ω)
    (hne : Ω.Nonempty) :
    ((n : ℝ) - 1) ^ (n - 1) *
        (surfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).real univ *
        ((surfaceMeasure (interior Ω)).real univ) ^ (n - 2) =
      (∫ x, boundaryMeanCurvature Ω x ∂surfaceMeasure (interior Ω)) ^ (n - 1) ↔
      ∃ (c : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r ∧ Ω = closedBall c r :=
  agostinianiFogagnoloMazzieri_minkowski_eq_iff_closedBall hn hΩ
    (hΩ.isOuterMinimizing_of_convex hconv) hne

/-- **Three-Dimensional Classical Minkowski Inequality for Convex Smooth Domains**: for every convex
compact smooth-boundary domain `Ω ⊆ ℝ³`,
`Real.sqrt (16 * Real.pi * P(Ω)) ≤ ∫_{∂Ω} H_{∂Ω} dσ`. -/
@[megatheorem_corollary]
theorem huisken_minkowski_three_of_convex {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsCompactSmoothDomain Ω) (hconv : Convex ℝ Ω) :
    Real.sqrt (16 * Real.pi * (TauCeti.perimeter volume ⊤ Ω).toReal) ≤
      ∫ x, boundaryMeanCurvature Ω x ∂surfaceMeasure (interior Ω) :=
  huisken_minkowski_three hΩ (hΩ.isOuterMinimizing_of_convex hconv)

/-- **Three-Dimensional Classical Minkowski Equality Rigidity for Convex Smooth Domains**: for every
nonempty convex compact smooth-boundary domain `Ω ⊆ ℝ³`,
`Real.sqrt (16 * Real.pi * P(Ω)) = ∫_{∂Ω} H_{∂Ω} dσ` holds if and only if `Ω = closedBall c r` for
some `c ∈ ℝ³` and `r > 0`. -/
@[megatheorem_corollary]
theorem huisken_minkowski_three_eq_iff_closedBall_of_convex {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsCompactSmoothDomain Ω) (hconv : Convex ℝ Ω) (hne : Ω.Nonempty) :
    Real.sqrt (16 * Real.pi * (TauCeti.perimeter volume ⊤ Ω).toReal) =
        ∫ x, boundaryMeanCurvature Ω x ∂surfaceMeasure (interior Ω) ↔
      ∃ (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ), 0 < r ∧ Ω = closedBall c r :=
  huisken_minkowski_three_eq_iff_closedBall hΩ (hΩ.isOuterMinimizing_of_convex hconv) hne

end MegatheoremCorollaries

end PaperLib.SmoothBoundary
