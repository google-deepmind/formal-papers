module

public import PaperLib.Analysis.Complex.Fuchsian.NonElementary
public import PaperLib.Geometry.Hyperbolic.ConvexHull
public import PaperLib.Topology.SurfaceMappingClass.HyperbolicAxes
public import PaperLib.Topology.SurfaceMappingClass.HyperbolicEndpoint
public import Mathlib.GroupTheory.Commensurable

import PaperLib.Geometry.Hyperbolic.SurfaceWitness
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# Limit Sets, First and Second Kinds, Axis Automorphisms, and Convex Hulls of Fuchsian Groups

This module develops the topological and geometric theory of the limit set
`PaperLib.Fuchsian.limitSet Γ` on the ideal boundary `OnePoint ℝ` for subgroups `Γ ≤ PSL(2, ℝ)`,
together with their geodesic axis sets `PaperLib.Fuchsian.axisSet Γ`, axis-preserving
automorphism groups `PaperLib.Fuchsian.autAxes Γ`, isoaxiality `PaperLib.Fuchsian.IsIsoaxial`,
convex hulls `PaperLib.Fuchsian.convexHullLimitSet Γ`, and convex-cocompactness
`PaperLib.Fuchsian.IsConvexCocompact Γ`. All results are proved under standard Lean axioms.

## Main declarations

* `limitSet`, `limitSet_def`, `mem_limitSet_iff`, `isClosed_limitSet`, `limitSet_mono`,
  `limitSet_bot`, `limitSet_top`, `mem_limitSet_iff_mem_closure_orbit`, `smul_limitSet_eq`,
  `limitSet_conj`, `attractingFixedPoint_mem_limitSet`, `repellingFixedPoint_mem_limitSet`.
* `limitSet_eq_closure_hyperbolicFixedPoints`, `mem_closure_limitSet_sdiff_singleton`,
  `infinite_limitSet_of_isNonElementary`.
* `IsFirstKind`, `IsSecondKind`, `isSecondKind_iff_limitSet_ne_univ`,
  `isNowhereDense_limitSet_of_isSecondKind`.
* `axisSet`, `axisSet_conj`, `autAxes`, `le_autAxes`, `autAxes_conj`, `IsIsoaxial`,
  `autAxes_eq_of_isIsoaxial`, `isIsoaxial_of_commensurable`, `smul_limitSet_eq_of_mem_autAxes`,
  `commensurator_le_autAxes`.
* `convexHullLimitSet`, `isClosed_convexHullLimitSet`, `isGeodesicallyConvex_convexHullLimitSet`,
  `range_geodesicLine_subset_convexHullLimitSet`, `axis_subset_convexHullLimitSet`,
  `nonempty_convexHullLimitSet_of_isNonElementary`, `convexHullLimitSet_min`,
  `convexHullLimitSet_subset_of_isClosed_isGeodesicallyConvex`, `smul_convexHullLimitSet_eq`,
  `smul_convexHullLimitSet_eq_of_mem_autAxes`, `convexHullLimitSet_conj`, `IsConvexCocompact`,
  `IsConvexCocompact.discreteTopology`, `IsConvexCocompact.exists_compact_cover_convexHullLimitSet`,
  `isConvexCocompact_of_nonempty_convexHullLimitSet`, `IsConvexCocompact.not_isParabolic`,
  `not_isConvexCocompact_zpowers_upperRightHom`, `isConvexCocompact_bot`,
  `isConvexCocompact_conj_iff`.

## References

* A. F. Beardon (1983), *The Geometry of Discrete Groups*, Springer, New York.
  DOI: `10.1007/978-1-4612-1146-4`.
* B. Maskit (1987), *Kleinian Groups*, Springer, Berlin. DOI: `10.1007/978-3-642-61590-0`.
* J. Lehner (1964), *Discontinuous Groups and Automorphic Functions*, AMS, Providence, RI.
  DOI: `10.1090/surv/008`.
* S. J. Patterson (1976), *The limit set of a Fuchsian group*, Acta Math. 136 (1976), 241–273.
  DOI: `10.1007/bf02392046`.
* C. Series (1981), *The infinite word problem and limit sets in Fuchsian groups*, Ergodic Theory
  Dynam. Systems 1 (1981), 337–360. DOI: `10.1017/s0143385700001280`.
* J. P. Matelski (1976), *A compactness theorem for Fuchsian groups of the second kind*,
  Duke Math. J. 43 (1976), 829–840. DOI: `10.1215/s0012-7094-76-04364-7`.
* Greg McShane, *Geodesic intersections and isoxial Fuchsian groups*, arXiv:1709.08958 (2017)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Fuchsian Matrix MeasureTheory MulAction OnePoint Set Subgroup Topology
open UpperHalfPlane
open TauCeti.UpperHalfPlane
open TopologicalSpace (onePointCayleyEquiv cayleyEmbed cayleyClosedBallHomeo
  cayleyBallHomeomorph coe_cayleyBallHomeomorph coe_cayleyClosedBallHomeo
  coe_cayleyClosedBallHomeo_ball coe_cayleyClosedBallHomeo_sphere cayleyEmbed_apply
  coe_onePointCayleyEquiv_zero coe_onePointCayleyEquiv_infty coe_onePointCayleyEquiv_coe
  closure_cayleyEmbed_range_geodesicLine_inter_sphere)
open scoped MatrixGroups Pointwise Real Topology

namespace PaperLib.Fuchsian

open Matrix.SpecialLinearGroup (dilation)
open Matrix.ProjectiveSpecialLinearGroup (upperRightHom)

/-! ### 1. Cayley Bridge and Euclidean Contraction Bounds -/

private lemma pslIsHyperbolic_iff {g : PSL(2, ℝ)} :
    Matrix.ProjectiveSpecialLinearGroup.IsHyperbolic g ↔ IsHyperbolic g :=
  isHyperbolic_iff_exists_conj_dilation.trans (TauCeti.UpperHalfPlane.isHyperbolic_def g).symm

private lemma cayleyEmbed_eq_discCoordinate_I (z : ℍ) :
    cayleyEmbed z = discCoordinate UpperHalfPlane.I z := by
  rw [cayleyEmbed_apply, coe_cayleyBallHomeomorph, discCoordinate_I_eq]

private lemma coe_cayleyBoundary_eq_onePointCayleyEquiv (ξ : OnePoint ℝ) :
    (cayleyBoundary ξ : ℂ) = (onePointCayleyEquiv ξ : ℂ) := by
  cases ξ with
  | infty => rw [cayleyBoundary_infty, coe_onePointCayleyEquiv_infty]; rfl
  | coe x => rw [cayleyBoundary_coe, TauCeti.coe_boundaryCayley, coe_onePointCayleyEquiv_coe]

private lemma norm_cayleyEmbed_lt_one (z : ℍ) : ‖cayleyEmbed z‖ < 1 :=
  cayleyEmbed_apply z ▸ mem_ball_zero_iff.mp (cayleyBallHomeomorph z).property

private lemma cayleyEmbed_I : cayleyEmbed UpperHalfPlane.I = 0 := by
  rw [cayleyEmbed_eq_discCoordinate_I, discCoordinate_self]

private lemma cayleyEmbed_range : Set.range cayleyEmbed = Metric.ball (0 : ℂ) 1 :=
  (funext cayleyEmbed_eq_discCoordinate_I) ▸ range_discCoordinate UpperHalfPlane.I

private lemma cayleyEmbed_smul_closedBallHomeo (g : PSL(2, ℝ)) (z : ℍ) :
    (cayleyClosedBallHomeo g
      ⟨cayleyEmbed z, Metric.ball_subset_closedBall
        (mem_ball_zero_iff.mpr (norm_cayleyEmbed_lt_one z))⟩ : ℂ) =
      cayleyEmbed (g • z) :=
  coe_cayleyClosedBallHomeo_ball g z

private lemma norm_cayleyEmbed_sub_le_sinh_div_cosh (z w : ℍ) :
    ‖cayleyEmbed z - cayleyEmbed w‖ ≤
      Real.sinh (dist z w / 2) / Real.cosh (dist z UpperHalfPlane.I / 2) := by
  rw [cayleyEmbed_eq_discCoordinate_I, cayleyEmbed_eq_discCoordinate_I, norm_discCoordinate_I_sub]
  exact div_le_div_of_nonneg_left (Real.sinh_nonneg_iff.mpr (by positivity))
    (Real.cosh_pos _) (le_mul_of_one_le_right (Real.cosh_pos _).le (Real.one_le_cosh _))

private lemma cayleyDiskMapSL_sub (A : SL(2, ℝ)) {w₁ w₂ : ℂ} (hw₁ : ‖w₁‖ ≤ 1)
    (hw₂ : ‖w₂‖ ≤ 1) :
    TopologicalSpace.cayleyDiskMapSL A w₁ - TopologicalSpace.cayleyDiskMapSL A w₂ =
      4 * (w₁ - w₂) /
        (((((A 0 0 - A 1 1 : ℝ) : ℂ) + ((A 0 1 + A 1 0 : ℝ) : ℂ) * Complex.I) * w₁ +
            (((A 0 0 + A 1 1 : ℝ) : ℂ) - ((A 0 1 - A 1 0 : ℝ) : ℂ) * Complex.I)) *
          ((((A 0 0 - A 1 1 : ℝ) : ℂ) + ((A 0 1 + A 1 0 : ℝ) : ℂ) * Complex.I) * w₂ +
            (((A 0 0 + A 1 1 : ℝ) : ℂ) - ((A 0 1 - A 1 0 : ℝ) : ℂ) * Complex.I))) := by
  have hd₁ := TopologicalSpace.cayleyDenomSL_ne_zero A hw₁
  have hd₂ := TopologicalSpace.cayleyDenomSL_ne_zero A hw₂
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact A.det_coe
  let α : ℂ := ((A 0 0 + A 1 1 : ℝ) : ℂ) + ((A 0 1 - A 1 0 : ℝ) : ℂ) * Complex.I
  let β : ℂ := ((A 0 0 - A 1 1 : ℝ) : ℂ) - ((A 0 1 + A 1 0 : ℝ) : ℂ) * Complex.I
  let α' : ℂ := ((A 0 0 + A 1 1 : ℝ) : ℂ) - ((A 0 1 - A 1 0 : ℝ) : ℂ) * Complex.I
  let β' : ℂ := ((A 0 0 - A 1 1 : ℝ) : ℂ) + ((A 0 1 + A 1 0 : ℝ) : ℂ) * Complex.I
  have hid : α * α' - β * β' = 4 := by
    apply Complex.ext <;>
      simp only [α, β, α', β', Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
    · linear_combination 4 * hdet
    · ring
  change (α * w₁ + β) / (β' * w₁ + α') - (α * w₂ + β) / (β' * w₂ + α') =
    4 * (w₁ - w₂) / ((β' * w₁ + α') * (β' * w₂ + α'))
  rw [div_sub_div _ _ hd₁ hd₂, ← hid]; ring

private lemma cayleyEmbed_smul_I_eq_cayleyDiskMapSL (A : SL(2, ℝ)) :
    cayleyEmbed ((A : PSL(2, ℝ)) • UpperHalfPlane.I) =
      TopologicalSpace.cayleyDiskMapSL A 0 := by
  have h0 : (cayleyBallHomeomorph UpperHalfPlane.I : ℂ) = 0 := by
    rw [← cayleyEmbed_apply, cayleyEmbed_I]
  rw [cayleyEmbed_apply, ← coe_cayleyClosedBallHomeo_ball (A : PSL(2, ℝ)) UpperHalfPlane.I,
    coe_cayleyClosedBallHomeo, h0]; rfl

private lemma cayleyDiskMapSL_norm_coeff_sq (A : SL(2, ℝ)) :
    let α' : ℂ := ((A 0 0 + A 1 1 : ℝ) : ℂ) - ((A 0 1 - A 1 0 : ℝ) : ℂ) * Complex.I
    let β' : ℂ := ((A 0 0 - A 1 1 : ℝ) : ℂ) + ((A 0 1 + A 1 0 : ℝ) : ℂ) * Complex.I
    ‖α'‖ ^ 2 - ‖β'‖ ^ 2 = 4 ∧
      ‖cayleyEmbed ((A : PSL(2, ℝ)) • UpperHalfPlane.I)‖ = ‖β'‖ / ‖α'‖ ∧
      1 - ‖cayleyEmbed ((A : PSL(2, ℝ)) • UpperHalfPlane.I)‖ ^ 2 = 4 / ‖α'‖ ^ 2 := by
  intro α' β'
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact A.det_coe
  have hsq : ‖α'‖ ^ 2 - ‖β'‖ ^ 2 = 4 := by
    rw [Complex.sq_norm, Complex.sq_norm]
    simp only [α', β', Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    linear_combination 4 * hdet
  have hα0 : ‖α'‖ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero, zero_sub] at hsq; linarith [sq_nonneg ‖β'‖]
  have h0 : TopologicalSpace.cayleyDiskMapSL A 0 =
      (((A 0 0 - A 1 1 : ℝ) : ℂ) - ((A 0 1 + A 1 0 : ℝ) : ℂ) * Complex.I) / α' := by
    change ((((A 0 0 + A 1 1 : ℝ) : ℂ) + ((A 0 1 - A 1 0 : ℝ) : ℂ) * Complex.I) * 0 +
      (((A 0 0 - A 1 1 : ℝ) : ℂ) - ((A 0 1 + A 1 0 : ℝ) : ℂ) * Complex.I)) /
      ((((A 0 0 - A 1 1 : ℝ) : ℂ) + ((A 0 1 + A 1 0 : ℝ) : ℂ) * Complex.I) * 0 + α') =
      (((A 0 0 - A 1 1 : ℝ) : ℂ) - ((A 0 1 + A 1 0 : ℝ) : ℂ) * Complex.I) / α'
    simp only [mul_zero, zero_add]
  have hn_num : ‖(((A 0 0 - A 1 1 : ℝ) : ℂ) - ((A 0 1 + A 1 0 : ℝ) : ℂ) * Complex.I)‖ = ‖β'‖ := by
    rw [show (((A 0 0 - A 1 1 : ℝ) : ℂ) - ((A 0 1 + A 1 0 : ℝ) : ℂ) * Complex.I) =
      starRingEnd ℂ β' by simp [β', sub_eq_add_neg, mul_comm], Complex.norm_conj]
  have hnorm : ‖cayleyEmbed ((A : PSL(2, ℝ)) • UpperHalfPlane.I)‖ = ‖β'‖ / ‖α'‖ := by
    rw [cayleyEmbed_smul_I_eq_cayleyDiskMapSL, h0, norm_div, hn_num]
  refine ⟨hsq, hnorm, ?_⟩
  rw [hnorm, div_pow]; field_simp [hα0]; linarith

private lemma min_norm_cayleySphereHomeo_sub_le (g : PSL(2, ℝ)) {p₁ p₂ : OnePoint ℝ}
    (hp : p₁ ≠ p₂) (hgI : cayleyEmbed (g • UpperHalfPlane.I) ≠ 0) :
    min ‖(onePointCayleyEquiv (g • p₁) : ℂ) - cayleyEmbed (g • UpperHalfPlane.I)‖
        ‖(onePointCayleyEquiv (g • p₂) : ℂ) - cayleyEmbed (g • UpperHalfPlane.I)‖ ≤
      2 * (1 - ‖cayleyEmbed (g • UpperHalfPlane.I)‖ ^ 2) /
        (‖cayleyEmbed (g • UpperHalfPlane.I)‖ *
          ‖(onePointCayleyEquiv p₁ : ℂ) - (onePointCayleyEquiv p₂ : ℂ)‖) := by
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
  let α' : ℂ := ((A 0 0 + A 1 1 : ℝ) : ℂ) - ((A 0 1 - A 1 0 : ℝ) : ℂ) * Complex.I
  let β' : ℂ := ((A 0 0 - A 1 1 : ℝ) : ℂ) + ((A 0 1 + A 1 0 : ℝ) : ℂ) * Complex.I
  obtain ⟨hsq, hnorm, hone_sub⟩ := cayleyDiskMapSL_norm_coeff_sq A
  have hα0 : α' ≠ 0 := fun h0 ↦ by
    have : ‖α'‖ ^ 2 - ‖β'‖ ^ 2 = 4 := hsq
    rw [norm_eq_zero.mpr h0, zero_pow two_ne_zero, zero_sub] at this; linarith [sq_nonneg ‖β'‖]
  have hw_eq : ∀ p : OnePoint ℝ, (onePointCayleyEquiv ((A : PSL(2, ℝ)) • p) : ℂ) =
      TopologicalSpace.cayleyDiskMapSL A (onePointCayleyEquiv p : ℂ) := fun p ↦ by
    rw [← coe_cayleyClosedBallHomeo_sphere (A : PSL(2, ℝ)) p]; rfl
  let w₁ : ℂ := (onePointCayleyEquiv p₁ : ℂ)
  let w₂ : ℂ := (onePointCayleyEquiv p₂ : ℂ)
  have hw₁_norm : ‖w₁‖ = 1 := mem_sphere_zero_iff_norm.mp (onePointCayleyEquiv p₁).property
  have hw₂_norm : ‖w₂‖ = 1 := mem_sphere_zero_iff_norm.mp (onePointCayleyEquiv p₂).property
  have hdiff_ne : ‖w₁ - w₂‖ ≠ 0 := norm_ne_zero_iff.mpr
    (sub_ne_zero.mpr fun heq ↦ hp (onePointCayleyEquiv.injective (Subtype.ext heq)))
  have h_formula : ∀ w : ℂ, ‖w‖ = 1 →
      ‖TopologicalSpace.cayleyDiskMapSL A w - TopologicalSpace.cayleyDiskMapSL A 0‖ =
        (1 - ‖cayleyEmbed ((A : PSL(2, ℝ)) • UpperHalfPlane.I)‖ ^ 2) /
          ‖1 + (β' / α') * w‖ := fun w hw ↦ by
    have hid : ((((A 0 0 - A 1 1 : ℝ) : ℂ) + ((A 0 1 + A 1 0 : ℝ) : ℂ) * Complex.I) * w +
        (((A 0 0 + A 1 1 : ℝ) : ℂ) - ((A 0 1 - A 1 0 : ℝ) : ℂ) * Complex.I)) =
        α' * (1 + (β' / α') * w) := by
      rw [mul_add, mul_one, mul_comm (β' / α') w, ← mul_assoc, mul_comm α' w, mul_assoc,
        mul_div_cancel₀ _ hα0, add_comm, mul_comm w β']
    have hden_ne : ‖1 + (β' / α') * w‖ ≠ 0 := fun h0 ↦
      TopologicalSpace.cayleyDenomSL_ne_zero A hw.le (by rw [hid, norm_eq_zero.mp h0, mul_zero])
    have hden_eq : ‖β' * w + α'‖ * ‖α'‖ = ‖α'‖ ^ 2 * ‖1 + (β' / α') * w‖ := by
      rw [show β' * w + α' = α' * (1 + (β' / α') * w) by simpa [α', β'] using hid, norm_mul, sq]
      ring
    rw [cayleyDiskMapSL_sub A hw.le (by simp : ‖(0 : ℂ)‖ ≤ 1), sub_zero,
      show ((((A 0 0 - A 1 1 : ℝ) : ℂ) + ((A 0 1 + A 1 0 : ℝ) : ℂ) * Complex.I) * w +
        (((A 0 0 + A 1 1 : ℝ) : ℂ) - ((A 0 1 - A 1 0 : ℝ) : ℂ) * Complex.I)) = β' * w + α' by ring,
      show ((((A 0 0 - A 1 1 : ℝ) : ℂ) + ((A 0 1 + A 1 0 : ℝ) : ℂ) * Complex.I) * 0 +
        (((A 0 0 + A 1 1 : ℝ) : ℂ) - ((A 0 1 - A 1 0 : ℝ) : ℂ) * Complex.I)) = α' by ring,
      norm_div, norm_mul, Complex.norm_ofNat, hw, mul_one, norm_mul, hden_eq, hone_sub, div_div]
  have hsum : ‖cayleyEmbed ((A : PSL(2, ℝ)) • UpperHalfPlane.I)‖ * ‖w₁ - w₂‖ ≤
      ‖1 + (β' / α') * w₁‖ + ‖1 + (β' / α') * w₂‖ := by
    have htri := norm_sub_le (1 + (β' / α') * w₁) (1 + (β' / α') * w₂)
    rw [show (1 + (β' / α') * w₁) - (1 + (β' / α') * w₂) = (β' / α') * (w₁ - w₂) by ring,
      norm_mul, norm_div, ← hnorm] at htri
    exact htri
  have hmax : ‖cayleyEmbed ((A : PSL(2, ℝ)) • UpperHalfPlane.I)‖ * ‖w₁ - w₂‖ / 2 ≤
      max ‖1 + (β' / α') * w₁‖ ‖1 + (β' / α') * w₂‖ :=
    by linarith [le_max_left ‖1 + (β' / α') * w₁‖ ‖1 + (β' / α') * w₂‖,
      le_max_right ‖1 + (β' / α') * w₁‖ ‖1 + (β' / α') * w₂‖]
  have hgI_pos : 0 < ‖cayleyEmbed ((A : PSL(2, ℝ)) • UpperHalfPlane.I)‖ := norm_pos_iff.mpr hgI
  have hprod_pos : 0 < ‖cayleyEmbed ((A : PSL(2, ℝ)) • UpperHalfPlane.I)‖ * ‖w₁ - w₂‖ :=
    mul_pos hgI_pos (lt_of_le_of_ne (norm_nonneg _) hdiff_ne.symm)
  have h1_nonneg : 0 ≤ 1 - ‖cayleyEmbed ((A : PSL(2, ℝ)) • UpperHalfPlane.I)‖ ^ 2 := by
    have := norm_cayleyEmbed_lt_one ((A : PSL(2, ℝ)) • UpperHalfPlane.I)
    nlinarith [norm_nonneg (cayleyEmbed ((A : PSL(2, ℝ)) • UpperHalfPlane.I))]
  rw [hw_eq p₁, hw_eq p₂]
  conv_lhs => rw [cayleyEmbed_smul_I_eq_cayleyDiskMapSL A, h_formula w₁ hw₁_norm,
    h_formula w₂ hw₂_norm]
  suffices h : ∀ w : ℂ,
      ‖cayleyEmbed ((A : PSL(2, ℝ)) • UpperHalfPlane.I)‖ * ‖w₁ - w₂‖ / 2 ≤ ‖1 + (β' / α') * w‖ →
      (1 - ‖cayleyEmbed ((A : PSL(2, ℝ)) • UpperHalfPlane.I)‖ ^ 2) / ‖1 + (β' / α') * w‖ ≤
        2 * (1 - ‖cayleyEmbed ((A : PSL(2, ℝ)) • UpperHalfPlane.I)‖ ^ 2) /
          (‖cayleyEmbed ((A : PSL(2, ℝ)) • UpperHalfPlane.I)‖ * ‖w₁ - w₂‖) by
    rcases le_total ‖1 + (β' / α') * w₁‖ ‖1 + (β' / α') * w₂‖ with hle | hle
    · exact min_le_of_right_le (h w₂ ((max_eq_right hle) ▸ hmax))
    · exact min_le_of_left_le (h w₁ ((max_eq_left hle) ▸ hmax))
  intro w hm
  calc (1 - ‖cayleyEmbed ((A : PSL(2, ℝ)) • UpperHalfPlane.I)‖ ^ 2) / ‖1 + (β' / α') * w‖
      ≤ (1 - ‖cayleyEmbed ((A : PSL(2, ℝ)) • UpperHalfPlane.I)‖ ^ 2) /
          (‖cayleyEmbed ((A : PSL(2, ℝ)) • UpperHalfPlane.I)‖ * ‖w₁ - w₂‖ / 2) :=
        div_le_div_of_nonneg_left h1_nonneg (by positivity) hm
    _ = 2 * (1 - ‖cayleyEmbed ((A : PSL(2, ℝ)) • UpperHalfPlane.I)‖ ^ 2) /
          (‖cayleyEmbed ((A : PSL(2, ℝ)) • UpperHalfPlane.I)‖ * ‖w₁ - w₂‖) := by ring

/-! ### 2. Limit Set of a Subgroup of `PSL(2, ℝ)` -/

/-- The **limit set** of a subgroup `Γ ≤ PSL(2, ℝ)` on the ideal boundary `OnePoint ℝ`,
defined via the Cayley-disc closure of the `Γ`-orbit of `UpperHalfPlane.I`. -/
def limitSet (Γ : Subgroup PSL(2, ℝ)) : Set (OnePoint ℝ) :=
  onePointCayleyEquiv ⁻¹'
    {u : Metric.sphere (0 : ℂ) 1 |
      (u : ℂ) ∈ closure (cayleyEmbed '' MulAction.orbit Γ UpperHalfPlane.I)}

/-- Definitional unfolding of `PaperLib.Fuchsian.limitSet`. -/
theorem limitSet_def (Γ : Subgroup PSL(2, ℝ)) :
    limitSet Γ =
      onePointCayleyEquiv ⁻¹'
        {u : Metric.sphere (0 : ℂ) 1 |
          (u : ℂ) ∈ closure (cayleyEmbed '' MulAction.orbit Γ UpperHalfPlane.I)} := by
  rfl

/-- Membership characterization for `PaperLib.Fuchsian.limitSet`. -/
@[simp, grind =]
theorem mem_limitSet_iff {Γ : Subgroup PSL(2, ℝ)} {ξ : OnePoint ℝ} :
    ξ ∈ limitSet Γ ↔
      (onePointCayleyEquiv ξ : ℂ) ∈ closure (cayleyEmbed '' MulAction.orbit Γ UpperHalfPlane.I) :=
  Iff.rfl

/-- The limit set of any subgroup `Γ ≤ PSL(2, ℝ)` is closed in `OnePoint ℝ`. -/
theorem isClosed_limitSet (Γ : Subgroup PSL(2, ℝ)) : IsClosed (limitSet Γ) :=
  (isClosed_closure.preimage continuous_subtypeVal).preimage onePointCayleyEquiv.continuous

/-- Monotonicity of `PaperLib.Fuchsian.limitSet` with respect to subgroup inclusion. -/
theorem limitSet_mono {Γ Δ : Subgroup PSL(2, ℝ)} (h : Γ ≤ Δ) : limitSet Γ ⊆ limitSet Δ := by
  refine fun _ hξ ↦ closure_mono (Set.image_mono ?_) hξ
  rintro _ ⟨⟨g, hg⟩, rfl⟩; exact ⟨⟨g, h hg⟩, rfl⟩

/-- The trivial subgroup has empty limit set. -/
@[simp, grind =]
theorem limitSet_bot : limitSet (⊥ : Subgroup PSL(2, ℝ)) = ∅ := by
  ext ξ; simp only [mem_limitSet_iff, Set.mem_empty_iff_false, iff_false]
  rw [show MulAction.orbit (⊥ : Subgroup PSL(2, ℝ)) UpperHalfPlane.I = {UpperHalfPlane.I} by
    ext z; simp [MulAction.mem_orbit_iff, eq_comm], Set.image_singleton, cayleyEmbed_I,
    closure_singleton, Set.mem_singleton_iff]
  intro heq
  have h1 := mem_sphere_zero_iff_norm.mp (onePointCayleyEquiv ξ).property
  rw [heq, norm_zero] at h1; norm_num at h1

/-- The full group `PSL(2, ℝ)` has limit set equal to all of `OnePoint ℝ`. -/
@[simp, grind =]
theorem limitSet_top : limitSet (⊤ : Subgroup PSL(2, ℝ)) = Set.univ := by
  ext ξ; simp only [mem_limitSet_iff, Set.mem_univ, iff_true]
  have horb : MulAction.orbit (⊤ : Subgroup PSL(2, ℝ)) UpperHalfPlane.I = Set.univ :=
    Set.eq_univ_of_forall fun z ↦
      let ⟨g, hg⟩ := MulAction.exists_smul_eq PSL(2, ℝ) UpperHalfPlane.I z
      ⟨⟨g, Subgroup.mem_top g⟩, hg⟩
  rw [horb, Set.image_univ, cayleyEmbed_range, closure_ball 0 one_ne_zero]
  exact Metric.sphere_subset_closedBall (onePointCayleyEquiv ξ).property

private lemma mem_closure_cayleyEmbed_smul_iff (g : PSL(2, ℝ)) (S : Set ℍ) (ξ : OnePoint ℝ) :
    (onePointCayleyEquiv (g • ξ) : ℂ) ∈ closure (cayleyEmbed '' (g • S)) ↔
      (onePointCayleyEquiv ξ : ℂ) ∈ closure (cayleyEmbed '' S) := by
  let e := cayleyClosedBallHomeo g
  let i : Metric.closedBall (0 : ℂ) 1 → ℂ := Subtype.val
  have hi : Topology.IsClosedEmbedding i :=
    IsClosed.isClosedEmbedding_subtypeVal Metric.isClosed_closedBall
  let pt (z : ℍ) : Metric.closedBall (0 : ℂ) 1 :=
    ⟨cayleyEmbed z,
      Metric.ball_subset_closedBall (mem_ball_zero_iff.mpr (norm_cayleyEmbed_lt_one z))⟩
  let A : Set (Metric.closedBall (0 : ℂ) 1) := i ⁻¹' (cayleyEmbed '' S)
  have hA_img : i '' A = cayleyEmbed '' S := by
    ext w; exact ⟨fun ⟨x, hx, h⟩ ↦ h ▸ hx, fun ⟨z, hz, h⟩ ↦ ⟨pt z, ⟨z, hz, rfl⟩, h⟩⟩
  have heA : i '' (e '' A) = cayleyEmbed '' (g • S) := by
    ext w; constructor
    · rintro ⟨_, ⟨⟨x, hx⟩, ⟨z, hz, hzx⟩, rfl⟩, rfl⟩
      rw [show (⟨x, hx⟩ : Metric.closedBall (0 : ℂ) 1) = pt z from Subtype.ext hzx.symm]
      exact ⟨g • z, Set.smul_mem_smul_set hz, (cayleyEmbed_smul_closedBallHomeo g z).symm⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨e (pt z), ⟨pt z, ⟨z, hz, rfl⟩, rfl⟩, cayleyEmbed_smul_closedBallHomeo g z⟩
  let u : Metric.closedBall (0 : ℂ) 1 :=
    ⟨(onePointCayleyEquiv ξ : ℂ), Metric.sphere_subset_closedBall (onePointCayleyEquiv ξ).property⟩
  rw [← hA_img, ← heA, ← coe_cayleyClosedBallHomeo_sphere g ξ, hi.closure_image_eq,
    hi.closure_image_eq]
  change i (e u) ∈ i '' closure (e '' A) ↔ i u ∈ i '' closure A
  rw [hi.injective.mem_set_image, hi.injective.mem_set_image, ← e.image_closure A,
    e.injective.mem_set_image]

/-- **Basepoint independence of the limit set**: `ξ ∈ limitSet Γ` if and only if
`onePointCayleyEquiv ξ` lies in the closure of `cayleyEmbed '' orbit Γ z` for any `z : ℍ`. -/
theorem mem_limitSet_iff_mem_closure_orbit (Γ : Subgroup PSL(2, ℝ)) (z : ℍ) (ξ : OnePoint ℝ) :
    ξ ∈ limitSet Γ ↔
      (onePointCayleyEquiv ξ : ℂ) ∈ closure (cayleyEmbed '' MulAction.orbit Γ z) := by
  have hdist : ∀ a b : ℍ,
      (onePointCayleyEquiv ξ : ℂ) ∈ closure (cayleyEmbed '' MulAction.orbit Γ a) →
        (onePointCayleyEquiv ξ : ℂ) ∈ closure (cayleyEmbed '' MulAction.orbit Γ b) := by
    intro a b ha
    rw [Metric.mem_closure_iff] at ha ⊢
    intro ε hε
    let D : ℝ := dist a b
    obtain ⟨R, hRpos, hR⟩ : ∃ R : ℝ, 0 < R ∧ Real.sinh (D / 2) / Real.cosh (R / 2) < ε / 2 := by
      have ht : Tendsto (fun R : ℝ ↦ Real.sinh (D / 2) / Real.cosh (R / 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Real.tendsto_cosh_atTop.comp (tendsto_id.atTop_div_const zero_lt_two))
      obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp ht).2 (ε / 2) (half_pos hε))
      exact ⟨max R₀ 1, by positivity, hR₀ _ (le_max_left R₀ 1)⟩
    let r : ℝ := min (ε / 2) (1 - Real.tanh (R / 2))
    obtain ⟨w, ⟨_, ⟨γ, rfl⟩, rfl⟩, hw⟩ :=
      ha r (lt_min (half_pos hε) (sub_pos.mpr (Real.tanh_lt_one _)))
    have hnorm_ge : Real.tanh (R / 2) < ‖cayleyEmbed ((γ : PSL(2, ℝ)) • a)‖ := by
      have h1 : 1 = ‖(onePointCayleyEquiv ξ : ℂ)‖ :=
        (mem_sphere_zero_iff_norm.mp (onePointCayleyEquiv ξ).property).symm
      have htri := norm_le_norm_sub_add (onePointCayleyEquiv ξ : ℂ)
        (cayleyEmbed ((γ : PSL(2, ℝ)) • a))
      rw [← Complex.dist_eq] at htri
      linarith [show dist (onePointCayleyEquiv ξ : ℂ) (cayleyEmbed ((γ : PSL(2, ℝ)) • a)) < r from
        hw, min_le_right (ε / 2) (1 - Real.tanh (R / 2))]
    have hdist_ge : R < dist ((γ : PSL(2, ℝ)) • a) UpperHalfPlane.I := by
      rw [cayleyEmbed_eq_discCoordinate_I, norm_discCoordinate] at hnorm_ge
      linarith [Real.tanh_lt_tanh_iff.mp hnorm_ge]
    have hclose : dist (cayleyEmbed ((γ : PSL(2, ℝ)) • a)) (cayleyEmbed ((γ : PSL(2, ℝ)) • b)) <
        ε / 2 := by
      rw [Complex.dist_eq]
      refine (norm_cayleyEmbed_sub_le_sinh_div_cosh _ _).trans_lt ?_
      rw [show dist ((γ : PSL(2, ℝ)) • a) ((γ : PSL(2, ℝ)) • b) = D from dist_smul _ _ _]
      have hcosh : Real.cosh (R / 2) ≤
          Real.cosh (dist ((γ : PSL(2, ℝ)) • a) UpperHalfPlane.I / 2) := by
        rw [Real.cosh_le_cosh, abs_of_pos (half_pos hRpos),
          abs_of_nonneg (div_nonneg dist_nonneg two_pos.le)]
        linarith
      exact (div_le_div_of_nonneg_left (Real.sinh_nonneg_iff.mpr (by positivity))
        (Real.cosh_pos _) hcosh).trans_lt hR
    refine ⟨cayleyEmbed ((γ : PSL(2, ℝ)) • b), ⟨(γ : PSL(2, ℝ)) • b, ⟨γ, rfl⟩, rfl⟩, ?_⟩
    have htri := dist_triangle (onePointCayleyEquiv ξ : ℂ) (cayleyEmbed ((γ : PSL(2, ℝ)) • a))
      (cayleyEmbed ((γ : PSL(2, ℝ)) • b))
    linarith [show dist (onePointCayleyEquiv ξ : ℂ) (cayleyEmbed ((γ : PSL(2, ℝ)) • a)) < r from hw,
      min_le_left (ε / 2) (1 - Real.tanh (R / 2))]
  exact ⟨hdist UpperHalfPlane.I z, hdist z UpperHalfPlane.I⟩

/-- The limit set `limitSet Γ` is `Γ`-invariant. -/
theorem smul_limitSet_eq {Γ : Subgroup PSL(2, ℝ)} {γ : PSL(2, ℝ)} (hγ : γ ∈ Γ) :
    γ • limitSet Γ = limitSet Γ := by
  have horb : γ • MulAction.orbit Γ UpperHalfPlane.I = MulAction.orbit Γ UpperHalfPlane.I := by
    ext w; constructor
    · rintro ⟨_, ⟨⟨g, hg⟩, rfl⟩, rfl⟩; exact ⟨⟨γ * g, Γ.mul_mem hγ hg⟩, mul_smul γ g _⟩
    · rintro ⟨⟨g, hg⟩, rfl⟩
      exact ⟨(γ⁻¹ * g) • UpperHalfPlane.I, ⟨⟨γ⁻¹ * g, Γ.mul_mem (Γ.inv_mem hγ) hg⟩, rfl⟩,
        by change γ • ((γ⁻¹ * g) • UpperHalfPlane.I) = g • UpperHalfPlane.I
           rw [← mul_smul, mul_inv_cancel_left]⟩
  ext ξ
  rw [Set.mem_smul_set_iff_inv_smul_mem, mem_limitSet_iff, mem_limitSet_iff,
    ← mem_closure_cayleyEmbed_smul_iff γ, smul_inv_smul, horb]

/-- Conjugation equivariance of `PaperLib.Fuchsian.limitSet`. -/
@[simp, grind =]
theorem limitSet_conj (g : PSL(2, ℝ)) (Γ : Subgroup PSL(2, ℝ)) :
    limitSet (ConjAct.toConjAct g • Γ) = g • limitSet Γ := by
  have horb : MulAction.orbit ↥(ConjAct.toConjAct g • Γ) (g • UpperHalfPlane.I) =
      g • MulAction.orbit Γ UpperHalfPlane.I := by
    ext w; constructor
    · rintro ⟨⟨k, hk⟩, rfl⟩
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv,
        ConjAct.toConjAct_smul, inv_inv] at hk
      exact ⟨(g⁻¹ * k * g) • UpperHalfPlane.I, ⟨⟨g⁻¹ * k * g, hk⟩, rfl⟩,
        by simp [Subgroup.smul_def, mul_smul]⟩
    · rintro ⟨_, ⟨⟨k, hk⟩, rfl⟩, rfl⟩
      refine ⟨⟨g * k * g⁻¹, Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr ?_⟩,
        by simp [Subgroup.smul_def, mul_smul]⟩
      rw [← ConjAct.toConjAct_inv, ConjAct.toConjAct_smul, inv_inv]; simpa [mul_assoc] using hk
  ext ξ
  rw [Set.mem_smul_set_iff_inv_smul_mem,
    mem_limitSet_iff_mem_closure_orbit _ (g • UpperHalfPlane.I), horb, mem_limitSet_iff]
  have h := mem_closure_cayleyEmbed_smul_iff g (MulAction.orbit Γ UpperHalfPlane.I) (g⁻¹ • ξ)
  rwa [smul_inv_smul] at h

/-- The attracting fixed point of any hyperbolic element of `Γ` lies in `limitSet Γ`. -/
theorem attractingFixedPoint_mem_limitSet {Γ : Subgroup PSL(2, ℝ)} {g : PSL(2, ℝ)}
    (hg_mem : g ∈ Γ) (hg : IsHyperbolic g) : attractingFixedPoint hg ∈ limitSet Γ := by
  obtain ⟨σ, s, hs, hconj⟩ := (TauCeti.UpperHalfPlane.isHyperbolic_def g).mp hg
  have hlim := tendsto_discCoordinate_I_pow_smul_of_eq_conj_dilation hs hconj UpperHalfPlane.I
  rw [← attractingFixedPoint_eq_of_conj_dilation hs hconj hg,
    coe_cayleyBoundary_eq_onePointCayleyEquiv] at hlim
  rw [mem_limitSet_iff]
  exact mem_closure_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦
    ⟨(g ^ n) • UpperHalfPlane.I, ⟨⟨g ^ n, Γ.pow_mem hg_mem n⟩, Subgroup.smul_def _ _⟩,
      cayleyEmbed_eq_discCoordinate_I ((g ^ n) • UpperHalfPlane.I)⟩)

/-- The repelling fixed point of any hyperbolic element of `Γ` lies in `limitSet Γ`. -/
theorem repellingFixedPoint_mem_limitSet {Γ : Subgroup PSL(2, ℝ)} {g : PSL(2, ℝ)}
    (hg_mem : g ∈ Γ) (hg : IsHyperbolic g) : repellingFixedPoint hg ∈ limitSet Γ := by
  rw [← attractingFixedPoint_inv hg]
  exact attractingFixedPoint_mem_limitSet (Γ.inv_mem hg_mem) (isHyperbolic_inv_iff.mpr hg)

/-! ### 3. Limit Sets of Non-Elementary Subgroups and First/Second Kind -/

private lemma exists_cayleyEmbed_tendsto_of_mem_limitSet {Γ : Subgroup PSL(2, ℝ)}
    {ξ : OnePoint ℝ} (hξ : ξ ∈ limitSet Γ) :
    ∃ γ : ℕ → Γ,
      Tendsto (fun n ↦ cayleyEmbed ((γ n : PSL(2, ℝ)) • UpperHalfPlane.I)) atTop
        (𝓝 (onePointCayleyEquiv ξ : ℂ)) := by
  rw [mem_limitSet_iff, mem_closure_iff_seq_limit] at hξ
  obtain ⟨x, hx_mem, hx_lim⟩ := hξ
  choose z hz_orb hz_eq using hx_mem
  choose γ hγ_eq using hz_orb
  exact ⟨γ, hx_lim.congr fun n ↦ by rw [← hz_eq n, ← hγ_eq n]; rfl⟩

/-- For any non-elementary subgroup `Γ ≤ PSL(2, ℝ)`, `limitSet Γ` equals the closure of the set
of hyperbolic fixed points of elements of `Γ`. -/
theorem limitSet_eq_closure_hyperbolicFixedPoints {Γ : Subgroup PSL(2, ℝ)}
    (hΓ : IsNonElementary Γ) :
    limitSet Γ =
      closure {ξ : OnePoint ℝ | ∃ g ∈ Γ, ∃ hg : IsHyperbolic g, ξ = attractingFixedPoint hg} := by
  refine subset_antisymm ?_ (closure_minimal (by
    rintro _ ⟨_, hg_mem, hg, rfl⟩
    exact attractingFixedPoint_mem_limitSet hg_mem hg) (isClosed_limitSet Γ))
  obtain ⟨h, hh_mem, hh_hyp'⟩ := hΓ.exists_isHyperbolic
  have hh_hyp : IsHyperbolic h := pslIsHyperbolic_iff.mp hh_hyp'
  let p₁ : OnePoint ℝ := attractingFixedPoint hh_hyp
  let p₂ : OnePoint ℝ := repellingFixedPoint hh_hyp
  have hp12 : p₁ ≠ p₂ := attractingFixedPoint_ne_repellingFixedPoint hh_hyp
  intro ξ hξ
  obtain ⟨γ, hγ_lim⟩ := exists_cayleyEmbed_tendsto_of_mem_limitSet hξ
  have hnorm_lim : Tendsto (fun n ↦ ‖cayleyEmbed ((γ n : PSL(2, ℝ)) • UpperHalfPlane.I)‖)
      atTop (𝓝 1) := by
    have hsp := mem_sphere_zero_iff_norm.mp (onePointCayleyEquiv ξ).property
    simpa [hsp] using hγ_lim.norm
  have hev_ne : ∀ᶠ n in atTop, cayleyEmbed ((γ n : PSL(2, ℝ)) • UpperHalfPlane.I) ≠ 0 :=
    (hnorm_lim.eventually (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1))).mono fun _ hn ↦
      norm_ne_zero_iff.mp (by linarith)
  have hmin_lim : Tendsto (fun n ↦
      min ‖(onePointCayleyEquiv ((γ n : PSL(2, ℝ)) • p₁) : ℂ) -
            cayleyEmbed ((γ n : PSL(2, ℝ)) • UpperHalfPlane.I)‖
          ‖(onePointCayleyEquiv ((γ n : PSL(2, ℝ)) • p₂) : ℂ) -
            cayleyEmbed ((γ n : PSL(2, ℝ)) • UpperHalfPlane.I)‖) atTop (𝓝 0) := by
    have hden_ne : (1 : ℝ) *
        ‖(onePointCayleyEquiv p₁ : ℂ) - (onePointCayleyEquiv p₂ : ℂ)‖ ≠ 0 := by
      rw [one_mul, norm_ne_zero_iff, sub_ne_zero]
      exact fun heq ↦ hp12 (onePointCayleyEquiv.injective (Subtype.ext heq))
    have hdiv := (((tendsto_const_nhds (x := (1 : ℝ))).sub (hnorm_lim.pow 2)).const_mul 2).div
      (hnorm_lim.mul_const ‖(onePointCayleyEquiv p₁ : ℂ) - (onePointCayleyEquiv p₂ : ℂ)‖) hden_ne
    rw [show (2 * (1 - (1 : ℝ) ^ 2)) / _ = (0 : ℝ) by norm_num] at hdiv
    exact squeeze_zero'
      (Filter.Eventually.of_forall fun _ ↦ le_min (norm_nonneg _) (norm_nonneg _))
      (hev_ne.mono fun n hn ↦ min_norm_cayleySphereHomeo_sub_le (γ n : PSL(2, ℝ)) hp12 hn) hdiv
  rw [← onePointCayleyEquiv.injective.mem_set_image,
    ← onePointCayleyEquiv.isClosedEmbedding.closure_image_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hγ_lim (ε / 2) (half_pos hε)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hmin_lim (ε / 2) (half_pos hε)
  let n := max N M
  have h1 := hN n (le_max_left N M)
  have h2 := hM n (le_max_right N M)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_min (norm_nonneg _) (norm_nonneg _))] at h2
  suffices hstep : ∀ (p : OnePoint ℝ) (k : PSL(2, ℝ)), k ∈ Γ →
      (∃ hk : IsHyperbolic k, p = attractingFixedPoint hk) →
      ‖(onePointCayleyEquiv p : ℂ) - cayleyEmbed ((γ n : PSL(2, ℝ)) • UpperHalfPlane.I)‖ <
        ε / 2 →
      ∃ y ∈ onePointCayleyEquiv ''
          {ζ : OnePoint ℝ | ∃ g ∈ Γ, ∃ hg : IsHyperbolic g, ζ = attractingFixedPoint hg},
        dist (onePointCayleyEquiv ξ) y < ε by
    rcases min_lt_iff.mp h2 with hleft | hright
    · exact hstep ((γ n : PSL(2, ℝ)) • p₁) ((γ n : PSL(2, ℝ)) * h * (γ n : PSL(2, ℝ))⁻¹)
        (Γ.mul_mem (Γ.mul_mem (γ n).property hh_mem) (Γ.inv_mem (γ n).property))
        ⟨isHyperbolic_conj _ hh_hyp, (attractingFixedPoint_conj _ hh_hyp).symm⟩ hleft
    · exact hstep ((γ n : PSL(2, ℝ)) • p₂) ((γ n : PSL(2, ℝ)) * h⁻¹ * (γ n : PSL(2, ℝ))⁻¹)
        (Γ.mul_mem (Γ.mul_mem (γ n).property (Γ.inv_mem hh_mem)) (Γ.inv_mem (γ n).property))
        ⟨isHyperbolic_conj _ (isHyperbolic_inv_iff.mpr hh_hyp), by
          rw [attractingFixedPoint_conj _ (isHyperbolic_inv_iff.mpr hh_hyp),
            attractingFixedPoint_inv]⟩ hright
  intro p k hk_mem ⟨hk_hyp, hp_eq⟩ hlt
  refine ⟨onePointCayleyEquiv p, ⟨p, ⟨k, hk_mem, hk_hyp, hp_eq⟩, rfl⟩, ?_⟩
  rw [Subtype.dist_eq, Complex.dist_eq, norm_sub_rev]
  calc ‖(onePointCayleyEquiv p : ℂ) - (onePointCayleyEquiv ξ : ℂ)‖
      ≤ ‖(onePointCayleyEquiv p : ℂ) - cayleyEmbed ((γ n : PSL(2, ℝ)) • UpperHalfPlane.I)‖ +
          ‖cayleyEmbed ((γ n : PSL(2, ℝ)) • UpperHalfPlane.I) - (onePointCayleyEquiv ξ : ℂ)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hlt (by simpa [Complex.dist_eq] using h1)
    _ = ε := add_halves ε

/-- For a non-elementary subgroup `Γ ≤ PSL(2, ℝ)`, `limitSet Γ` is perfect (has no isolated
points). -/
theorem mem_closure_limitSet_sdiff_singleton {Γ : Subgroup PSL(2, ℝ)} (hΓ : IsNonElementary Γ)
    {ξ : OnePoint ℝ} (hξ : ξ ∈ limitSet Γ) : ξ ∈ closure (limitSet Γ \ {ξ}) := by
  rw [mem_closure_iff]
  intro U hU hxU
  by_contra hnone
  have hsub : U ∩ limitSet Γ ⊆ {ξ} := fun y hy ↦ by
    by_contra hyne; exact hnone ⟨y, hy.1, hy.2, hyne⟩
  have hξ_cl : ξ ∈ closure {ζ : OnePoint ℝ | ∃ g ∈ Γ, ∃ hg : IsHyperbolic g,
      ζ = attractingFixedPoint hg} := limitSet_eq_closure_hyperbolicFixedPoints hΓ ▸ hξ
  obtain ⟨ζ, hζU, g, hg_mem, hg_hyp, rfl⟩ := (mem_closure_iff.mp hξ_cl) U hU hxU
  have hζ_eq : attractingFixedPoint hg_hyp = ξ :=
    hsub ⟨hζU, attractingFixedPoint_mem_limitSet hg_mem hg_hyp⟩
  subst hζ_eq
  obtain ⟨h₁, hh₁_mem, h₂, hh₂_mem, h_indep⟩ :=
    (isNonElementary_iff_exists_areIndependentHyperbolic Γ).mp hΓ
  rw [Matrix.ProjectiveSpecialLinearGroup.areIndependentHyperbolic_def] at h_indep
  obtain ⟨hh₁_hyp', hh₂_hyp', hdisj⟩ := h_indep
  have hh₁_hyp : IsHyperbolic h₁ := pslIsHyperbolic_iff.mp hh₁_hyp'
  have hh₂_hyp : IsHyperbolic h₂ := pslIsHyperbolic_iff.mp hh₂_hyp'
  have hpick : ∃ ζ ∈ limitSet Γ, ζ ≠ attractingFixedPoint hg_hyp ∧
      ζ ≠ repellingFixedPoint hg_hyp := by
    let a₁ := attractingFixedPoint hh₁_hyp; let r₁ := repellingFixedPoint hh₁_hyp
    let a₂ := attractingFixedPoint hh₂_hyp
    have hnot₂ : a₂ ∉ fixedBy (OnePoint ℝ) h₁ :=
      Set.disjoint_right.mp hdisj (smul_attractingFixedPoint hh₂_hyp)
    by_cases h1 : a₁ ≠ attractingFixedPoint hg_hyp ∧ a₁ ≠ repellingFixedPoint hg_hyp
    · exact ⟨a₁, attractingFixedPoint_mem_limitSet hh₁_mem hh₁_hyp, h1.1, h1.2⟩
    · by_cases h2 : r₁ ≠ attractingFixedPoint hg_hyp ∧ r₁ ≠ repellingFixedPoint hg_hyp
      · exact ⟨r₁, repellingFixedPoint_mem_limitSet hh₁_mem hh₁_hyp, h2.1, h2.2⟩
      · by_cases h3 : a₂ ≠ attractingFixedPoint hg_hyp ∧ a₂ ≠ repellingFixedPoint hg_hyp
        · exact ⟨a₂, attractingFixedPoint_mem_limitSet hh₂_mem hh₂_hyp, h3.1, h3.2⟩
        · exfalso; push Not at h1 h2 h3
          have h1' : a₁ = attractingFixedPoint hg_hyp ∨ a₁ = repellingFixedPoint hg_hyp := by
            by_cases h : a₁ = attractingFixedPoint hg_hyp <;> [exact Or.inl h; exact Or.inr (h1 h)]
          have h2' : r₁ = attractingFixedPoint hg_hyp ∨ r₁ = repellingFixedPoint hg_hyp := by
            by_cases h : r₁ = attractingFixedPoint hg_hyp <;> [exact Or.inl h; exact Or.inr (h2 h)]
          have h3' : a₂ = attractingFixedPoint hg_hyp ∨ a₂ = repellingFixedPoint hg_hyp := by
            by_cases h : a₂ = attractingFixedPoint hg_hyp <;> [exact Or.inl h; exact Or.inr (h3 h)]
          rcases h1' with h₁a | h₁a <;> rcases h2' with h₂a | h₂a <;> rcases h3' with h₃a | h₃a
          all_goals first
            | exact attractingFixedPoint_ne_repellingFixedPoint hh₁_hyp (h₁a.trans h₂a.symm)
            | exact hnot₂ (h₃a ▸ h₁a ▸ smul_attractingFixedPoint hh₁_hyp)
            | exact hnot₂ (h₃a ▸ h₂a ▸ smul_repellingFixedPoint hh₁_hyp)
  obtain ⟨ζ, hζ_mem, hζ_ne_att, hζ_ne_rep⟩ := hpick
  obtain ⟨n, hnU⟩ := ((tendsto_pow_smul_attractingFixedPoint hg_hyp hζ_ne_rep).eventually
    (hU.mem_nhds hxU)).exists
  have hn_mem : (g ^ n) • ζ ∈ limitSet Γ := by
    rw [← smul_limitSet_eq (Γ.pow_mem hg_mem n)]; exact Set.smul_mem_smul_set hζ_mem
  have hn_ne : (g ^ n) • ζ ≠ attractingFixedPoint hg_hyp := fun heq ↦ hζ_ne_att
    (MulAction.injective (g ^ n) (heq.trans
      ((stabilizer PSL(2, ℝ) _).pow_mem (smul_attractingFixedPoint hg_hyp) n).symm))
  exact hnone ⟨(g ^ n) • ζ, hnU, hn_mem, hn_ne⟩

/-- The limit set of any non-elementary subgroup `Γ ≤ PSL(2, ℝ)` is infinite. -/
theorem infinite_limitSet_of_isNonElementary {Γ : Subgroup PSL(2, ℝ)} (hΓ : IsNonElementary Γ) :
    (limitSet Γ).Infinite := by
  obtain ⟨h₁, hh₁_mem, hh₁_hyp'⟩ := hΓ.exists_isHyperbolic
  have hh₁_hyp : IsHyperbolic h₁ := pslIsHyperbolic_iff.mp hh₁_hyp'
  intro hfin
  have hmem := mem_closure_limitSet_sdiff_singleton hΓ
    (attractingFixedPoint_mem_limitSet hh₁_mem hh₁_hyp)
  rw [(hfin.subset Set.sdiff_subset).isClosed.closure_eq] at hmem
  exact hmem.2 rfl

/-- A subgroup `Γ ≤ PSL(2, ℝ)` is of the **first kind** if its limit set is all of `OnePoint ℝ`. -/
def IsFirstKind (Γ : Subgroup PSL(2, ℝ)) : Prop := limitSet Γ = Set.univ

/-- Definitional unfolding of `PaperLib.Fuchsian.IsFirstKind`. -/
lemma isFirstKind_def (Γ : Subgroup PSL(2, ℝ)) : IsFirstKind Γ ↔ limitSet Γ = Set.univ := Iff.rfl

/-- Characterization of `PaperLib.Fuchsian.IsFirstKind`. -/
@[simp, grind =]
theorem isFirstKind_iff {Γ : Subgroup PSL(2, ℝ)} : IsFirstKind Γ ↔ limitSet Γ = Set.univ := Iff.rfl

/-- `PSL(2, ℝ)` itself is of the first kind. -/
theorem isFirstKind_top : IsFirstKind (⊤ : Subgroup PSL(2, ℝ)) := limitSet_top

/-- Conjugation invariance of `PaperLib.Fuchsian.IsFirstKind`. -/
theorem isFirstKind_conj_iff (g : PSL(2, ℝ)) (Γ : Subgroup PSL(2, ℝ)) :
    IsFirstKind (ConjAct.toConjAct g • Γ) ↔ IsFirstKind Γ := by
  rw [isFirstKind_def, isFirstKind_def, limitSet_conj]
  constructor
  · intro h; simpa [smul_smul] using congrArg (g⁻¹ • ·) h
  · intro h; rw [h]; ext ξ; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨g⁻¹ • ξ, trivial, smul_inv_smul g ξ⟩⟩

/-- A subgroup `Γ ≤ PSL(2, ℝ)` is of the **second kind** if its limit set is a proper subset of
`OnePoint ℝ`. -/
def IsSecondKind (Γ : Subgroup PSL(2, ℝ)) : Prop := (limitSet Γ)ᶜ.Nonempty

/-- Definitional unfolding of `PaperLib.Fuchsian.IsSecondKind`. -/
lemma isSecondKind_def (Γ : Subgroup PSL(2, ℝ)) : IsSecondKind Γ ↔ (limitSet Γ)ᶜ.Nonempty := Iff.rfl

/-- Characterization of `PaperLib.Fuchsian.IsSecondKind`. -/
@[simp, grind =]
theorem isSecondKind_iff {Γ : Subgroup PSL(2, ℝ)} : IsSecondKind Γ ↔ (limitSet Γ)ᶜ.Nonempty :=
    Iff.rfl

/-- `IsSecondKind Γ` holds if and only if `limitSet Γ ≠ Set.univ`. -/
theorem isSecondKind_iff_limitSet_ne_univ (Γ : Subgroup PSL(2, ℝ)) :
    IsSecondKind Γ ↔ limitSet Γ ≠ Set.univ := Set.nonempty_compl

/-- `¬ IsSecondKind Γ ↔ IsFirstKind Γ`. -/
theorem not_isSecondKind_iff (Γ : Subgroup PSL(2, ℝ)) : ¬ IsSecondKind Γ ↔ IsFirstKind Γ := by
  rw [isSecondKind_iff_limitSet_ne_univ, not_ne_iff, isFirstKind_def]

/-- Conjugation invariance of `PaperLib.Fuchsian.IsSecondKind`. -/
theorem isSecondKind_conj_iff (g : PSL(2, ℝ)) (Γ : Subgroup PSL(2, ℝ)) :
    IsSecondKind (ConjAct.toConjAct g • Γ) ↔ IsSecondKind Γ := by
  rw [← not_iff_not, not_isSecondKind_iff, not_isSecondKind_iff, isFirstKind_conj_iff]

/-- For a non-elementary subgroup `Γ ≤ PSL(2, ℝ)` of the second kind, `limitSet Γ` is nowhere
dense in `OnePoint ℝ`. -/
theorem isNowhereDense_limitSet_of_isSecondKind {Γ : Subgroup PSL(2, ℝ)} (hΓ : IsNonElementary Γ)
    (h2 : IsSecondKind Γ) : IsNowhereDense (limitSet Γ) := by
  rw [(isClosed_limitSet Γ).isNowhereDense_iff, eq_empty_iff_forall_notMem]
  obtain ⟨p, hp⟩ := h2
  intro ξ hξ
  have hcl : ξ ∈ closure {ζ : OnePoint ℝ | ∃ g ∈ Γ, ∃ hg : IsHyperbolic g,
      ζ = attractingFixedPoint hg} :=
        limitSet_eq_closure_hyperbolicFixedPoints hΓ ▸ interior_subset hξ
  obtain ⟨_, hmem_int, g, hg_mem, hg_hyp, rfl⟩ :=
    (mem_closure_iff.mp hcl) (interior (limitSet Γ)) isOpen_interior hξ
  have hne_rep : p ≠ repellingFixedPoint hg_hyp := fun heq ↦
    hp (heq ▸ repellingFixedPoint_mem_limitSet hg_mem hg_hyp)
  obtain ⟨n, hn_int⟩ := ((tendsto_pow_smul_attractingFixedPoint hg_hyp hne_rep).eventually
    (isOpen_interior.mem_nhds hmem_int)).exists
  have hn_lim : (g ^ n) • p ∈ limitSet Γ := interior_subset hn_int
  rw [← smul_limitSet_eq (Γ.pow_mem hg_mem n), Set.smul_mem_smul_set_iff] at hn_lim
  exact hp hn_lim

/-! ### 4. Geodesic Axis Sets, Axis Automorphisms, and Isoaxiality -/

private lemma range_geodesicLine_hyperbolicAxis_congr {a b : PSL(2, ℝ)} (hab : a = b)
    (ha : IsHyperbolic a) (hb : IsHyperbolic b) :
    Set.range (geodesicLine (hyperbolicAxis ha)) =
      Set.range (geodesicLine (hyperbolicAxis hb)) := by subst hab; rfl

/-- The set of hyperbolic axes (`Set ℍ`) of all hyperbolic elements in `Γ ≤ PSL(2, ℝ)`. -/
def axisSet (Γ : Subgroup PSL(2, ℝ)) : Set (Set ℍ) :=
  {L : Set ℍ | ∃ (g : PSL(2, ℝ)) (hg : IsHyperbolic g),
    g ∈ Γ ∧ L = Set.range (geodesicLine (hyperbolicAxis hg))}

/-- Definitional unfolding of `PaperLib.Fuchsian.axisSet`. -/
theorem axisSet_def (Γ : Subgroup PSL(2, ℝ)) :
    axisSet Γ = {L : Set ℍ | ∃ (g : PSL(2, ℝ)) (hg : IsHyperbolic g),
      g ∈ Γ ∧ L = Set.range (geodesicLine (hyperbolicAxis hg))} := by rfl

/-- Membership characterization for `PaperLib.Fuchsian.axisSet`. -/
@[grind =]
theorem mem_axisSet_iff {Γ : Subgroup PSL(2, ℝ)} {L : Set ℍ} :
    L ∈ axisSet Γ ↔ ∃ (g : PSL(2, ℝ)) (hg : IsHyperbolic g),
      g ∈ Γ ∧ L = Set.range (geodesicLine (hyperbolicAxis hg)) := Iff.rfl

/-- Monotonicity of `PaperLib.Fuchsian.axisSet`. -/
theorem axisSet_mono {Γ Δ : Subgroup PSL(2, ℝ)} (h : Γ ≤ Δ) : axisSet Γ ⊆ axisSet Δ :=
  fun _ ⟨g, hg, hgΓ, hL⟩ ↦ ⟨g, hg, h hgΓ, hL⟩

/-- The trivial subgroup has empty axis set. -/
@[simp, grind =]
theorem axisSet_bot : axisSet (⊥ : Subgroup PSL(2, ℝ)) = ∅ := by
  ext L; simp only [mem_axisSet_iff, Subgroup.mem_bot, Set.mem_empty_iff_false, iff_false]
  rintro ⟨g, hg, rfl, _⟩
  exact TauCeti.UpperHalfPlane.not_isOfFinOrder_of_isHyperbolic hg IsOfFinOrder.one

/-- Conjugation equivariance of `PaperLib.Fuchsian.axisSet`. -/
theorem axisSet_conj (g : PSL(2, ℝ)) (Γ : Subgroup PSL(2, ℝ)) :
    axisSet (ConjAct.toConjAct g • Γ) = (g • ·) '' axisSet Γ := by
  ext L; constructor
  · rintro ⟨k, hk_hyp, hk_mem, rfl⟩
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv,
      ConjAct.toConjAct_smul, inv_inv] at hk_mem
    have hhyp' : IsHyperbolic (g⁻¹ * k * g) := by simpa using isHyperbolic_conj g⁻¹ hk_hyp
    refine ⟨Set.range (geodesicLine (hyperbolicAxis hhyp')), ⟨_, hhyp', hk_mem, rfl⟩, ?_⟩
    change g • Set.range (geodesicLine (hyperbolicAxis hhyp')) =
      Set.range (geodesicLine (hyperbolicAxis hk_hyp))
    rw [range_geodesicLine_hyperbolicAxis_congr (show g⁻¹ * k * g = g⁻¹ * k * (g⁻¹)⁻¹ by simp)
      hhyp' (isHyperbolic_conj g⁻¹ hk_hyp), range_geodesicLine_hyperbolicAxis_conj g⁻¹ hk_hyp,
      smul_inv_smul]
  · rintro ⟨_, ⟨k, hk_hyp, hk_mem, rfl⟩, rfl⟩
    have hmem' : g * k * g⁻¹ ∈ ConjAct.toConjAct g • Γ := by
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv,
        ConjAct.toConjAct_smul, inv_inv]; simpa [mul_assoc] using hk_mem
    exact ⟨_, isHyperbolic_conj g hk_hyp, hmem',
      (range_geodesicLine_hyperbolicAxis_conj g hk_hyp).symm⟩

/-- Membership characterization for `axisSet (ConjAct.toConjAct g • Γ)`. -/
theorem mem_axisSet_conj {g : PSL(2, ℝ)} {Γ : Subgroup PSL(2, ℝ)} {L : Set ℍ} :
    L ∈ axisSet (ConjAct.toConjAct g • Γ) ↔ g⁻¹ • L ∈ axisSet Γ := by
  rw [axisSet_conj]
  exact ⟨fun ⟨L', hL', h⟩ ↦ h ▸ by simpa using hL', fun h ↦ ⟨g⁻¹ • L, h, by simp⟩⟩

/-- Every element of `Γ` preserves `axisSet Γ` setwise. -/
theorem smul_mem_axisSet {Γ : Subgroup PSL(2, ℝ)} {g : PSL(2, ℝ)} (hg : g ∈ Γ) {L : Set ℍ}
    (hL : L ∈ axisSet Γ) : g • L ∈ axisSet Γ := by
  obtain ⟨k, hk_hyp, hk_mem, rfl⟩ := hL
  exact ⟨g * k * g⁻¹, isHyperbolic_conj g hk_hyp,
    Γ.mul_mem (Γ.mul_mem hg hk_mem) (Γ.inv_mem hg),
    (range_geodesicLine_hyperbolicAxis_conj g hk_hyp).symm⟩

/-- Every non-elementary subgroup has nonempty axis set. -/
theorem nonempty_axisSet_of_isNonElementary {Γ : Subgroup PSL(2, ℝ)} (hΓ : IsNonElementary Γ) :
    (axisSet Γ).Nonempty := by
  obtain ⟨g, hg_mem, hg_hyp'⟩ := hΓ.exists_isHyperbolic
  exact ⟨Set.range (geodesicLine (hyperbolicAxis (pslIsHyperbolic_iff.mp hg_hyp'))),
    ⟨g, pslIsHyperbolic_iff.mp hg_hyp', hg_mem, rfl⟩⟩

/-- The subgroup `PaperLib.Fuchsian.autAxes Γ ≤ PSL(2, ℝ)` of all orientation-preserving hyperbolic
isometries preserving `axisSet Γ`. -/
def autAxes (Γ : Subgroup PSL(2, ℝ)) : Subgroup PSL(2, ℝ) where
  carrier := {g : PSL(2, ℝ) | (g • ·) '' axisSet Γ = axisSet Γ}
  mul_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq, show (fun L : Set ℍ ↦ (a * b) • L) = (a • ·) ∘ (b • ·) from
      funext fun L ↦ mul_smul a b L, Set.image_comp, hb, ha]
  one_mem' := by
    rw [Set.mem_ofPred_eq, show (fun L : Set ℍ ↦ (1 : PSL(2, ℝ)) • L) = id from
      funext fun L ↦ one_smul _ L, Set.image_id]
  inv_mem' {a} ha := by
    rw [Set.mem_ofPred_eq]; have ha_eq : (a • ·) '' axisSet Γ = axisSet Γ := ha
    ext L; constructor
    · rintro ⟨L', hL', hEq⟩
      rw [← ha_eq] at hL'; obtain ⟨L₀, _, hLL'⟩ := hL'
      dsimp only at hEq hLL'; rwa [← hEq, ← hLL', inv_smul_smul]
    · intro hL; exact ⟨a • L, ha_eq ▸ ⟨L, hL, rfl⟩, inv_smul_smul a L⟩

/-- Membership characterization for `PaperLib.Fuchsian.autAxes`. -/
@[simp, grind =]
theorem mem_autAxes_iff {Γ : Subgroup PSL(2, ℝ)} {g : PSL(2, ℝ)} :
    g ∈ autAxes Γ ↔ (g • ·) '' axisSet Γ = axisSet Γ := Iff.rfl

/-- Elementwise membership characterization for `PaperLib.Fuchsian.autAxes`. -/
theorem mem_autAxes_iff_forall {Γ : Subgroup PSL(2, ℝ)} {g : PSL(2, ℝ)} :
    g ∈ autAxes Γ ↔ ∀ L : Set ℍ, g • L ∈ axisSet Γ ↔ L ∈ axisSet Γ := by
  rw [mem_autAxes_iff]; constructor
  · intro h L
    exact ⟨fun hgL ↦ by obtain ⟨L', hL', hEq⟩ := h ▸ hgL; rwa [MulAction.injective g hEq.symm],
      fun hL ↦ h ▸ ⟨L, hL, rfl⟩⟩
  · intro h; ext L
    exact ⟨fun ⟨L', hL', hEq⟩ ↦ hEq ▸ (h L').mpr hL',
      fun hL ↦ ⟨g⁻¹ • L, (h (g⁻¹ • L)).mp (by simpa using hL), smul_inv_smul g L⟩⟩

/-- Every subgroup `Γ ≤ PSL(2, ℝ)` is contained in `autAxes Γ`. -/
theorem le_autAxes (Γ : Subgroup PSL(2, ℝ)) : Γ ≤ autAxes Γ := fun _ hg ↦
  mem_autAxes_iff_forall.mpr fun _ ↦
    ⟨fun hgL ↦ by simpa using smul_mem_axisSet (Γ.inv_mem hg) hgL, smul_mem_axisSet hg⟩

/-- Conjugation equivariance of `PaperLib.Fuchsian.autAxes`. -/
@[simp, grind =]
theorem autAxes_conj (g : PSL(2, ℝ)) (Γ : Subgroup PSL(2, ℝ)) :
    autAxes (ConjAct.toConjAct g • Γ) = ConjAct.toConjAct g • autAxes Γ := by
  ext h
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv,
    ConjAct.toConjAct_smul, inv_inv, mem_autAxes_iff_forall, mem_autAxes_iff_forall]
  refine ⟨fun hh L ↦ ?_, fun hh L ↦ ?_⟩
  · have := hh (g • L); simp only [mem_axisSet_conj, ← mul_smul, inv_mul_cancel, one_smul] at this
    rwa [← mul_assoc] at this
  · rw [mem_axisSet_conj, mem_axisSet_conj]; simpa [mul_smul] using hh (g⁻¹ • L)

/-- Two subgroups `Γ₁, Γ₂ ≤ PSL(2, ℝ)` are **isoaxial** if they share the same set of hyperbolic
axes. -/
def IsIsoaxial (Γ₁ Γ₂ : Subgroup PSL(2, ℝ)) : Prop := axisSet Γ₁ = axisSet Γ₂

/-- Definitional unfolding of `PaperLib.Fuchsian.IsIsoaxial`. -/
lemma isIsoaxial_def (Γ₁ Γ₂ : Subgroup PSL(2, ℝ)) :
    IsIsoaxial Γ₁ Γ₂ ↔ axisSet Γ₁ = axisSet Γ₂ := Iff.rfl

theorem IsIsoaxial.refl (Γ : Subgroup PSL(2, ℝ)) : IsIsoaxial Γ Γ := Eq.refl (axisSet Γ)

theorem IsIsoaxial.symm {Γ₁ Γ₂ : Subgroup PSL(2, ℝ)} (h : IsIsoaxial Γ₁ Γ₂) :
    IsIsoaxial Γ₂ Γ₁ := Eq.symm h

theorem IsIsoaxial.trans {Γ₁ Γ₂ Γ₃ : Subgroup PSL(2, ℝ)} (h₁ : IsIsoaxial Γ₁ Γ₂)
    (h₂ : IsIsoaxial Γ₂ Γ₃) : IsIsoaxial Γ₁ Γ₃ := Eq.trans h₁ h₂

/-- Isoaxial subgroups have identical axis-automorphism groups. -/
theorem autAxes_eq_of_isIsoaxial {Γ₁ Γ₂ : Subgroup PSL(2, ℝ)} (h : IsIsoaxial Γ₁ Γ₂) :
    autAxes Γ₁ = autAxes Γ₂ := by
  ext g; rw [mem_autAxes_iff, mem_autAxes_iff, (isIsoaxial_def _ _).mp h]

/-- Commensurable subgroups of `PSL(2, ℝ)` are isoaxial. -/
theorem isIsoaxial_of_commensurable {Γ₁ Γ₂ : Subgroup PSL(2, ℝ)}
    (h : Subgroup.Commensurable Γ₁ Γ₂) : IsIsoaxial Γ₁ Γ₂ := by
  have hsub : ∀ {A B : Subgroup PSL(2, ℝ)}, A.IsFiniteRelIndex B → axisSet B ⊆ axisSet A := by
    intro A B hAB L ⟨g, hg_hyp, hgB, hL⟩
    have : A.IsFiniteRelIndex B := hAB
    have hfin : Finite (B ⧸ A.subgroupOf B) := Subgroup.finite_quotient_of_finiteIndex
    let f : ℕ → (B ⧸ A.subgroupOf B) := fun n ↦ QuotientGroup.mk (⟨g, hgB⟩ ^ n)
    obtain ⟨m, n, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
    wlog hlt : m < n generalizing m n
    · exact this n m hne.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
    have hmemA : g ^ (n - m) ∈ A := by
      have hk := Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp heq.symm)
      have hexp : (((⟨g, hgB⟩ ^ n : B)⁻¹ * (⟨g, hgB⟩ ^ m : B) : B) : PSL(2, ℝ)) =
          (g ^ (n - m : ℕ))⁻¹ := by
        push_cast
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_neg, ← _root_.zpow_add,
          ← _root_.zpow_neg]
        congr 1; omega
      rw [hexp] at hk; exact A.inv_mem_iff.mp hk
    have hk_hyp : IsHyperbolic (g ^ (n - m)) := by
      rw [← zpow_natCast]
      exact pslIsHyperbolic_iff.mp ((isHyperbolic_zpow_iff (by omega)).mpr
        (pslIsHyperbolic_iff.mpr hg_hyp))
    have hinv : (g ^ (n - m)) • Set.range (geodesicLine (hyperbolicAxis hg_hyp)) =
        Set.range (geodesicLine (hyperbolicAxis hg_hyp)) := by
      have h1 : ∀ k : ℕ, (g ^ k) • Set.range (geodesicLine (hyperbolicAxis hg_hyp)) =
          Set.range (geodesicLine (hyperbolicAxis hg_hyp)) := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ', mul_smul, ih, smul_range_geodesicLine_hyperbolicAxis]
      exact h1 (n - m)
    exact ⟨g ^ (n - m), hk_hyp, hmemA,
      by rw [hL, range_geodesicLine_eq_hyperbolicAxis_of_smul_range_eq hk_hyp hinv]⟩
  exact subset_antisymm (hsub h.2) (hsub h.1)

/-- For any non-elementary `Γ ≤ PSL(2, ℝ)`, every `g ∈ autAxes Γ` leaves `limitSet Γ` invariant. -/
theorem smul_limitSet_eq_of_mem_autAxes {Γ : Subgroup PSL(2, ℝ)} (hΓ : IsNonElementary Γ)
    {g : PSL(2, ℝ)} (hg : g ∈ autAxes Γ) : g • limitSet Γ = limitSet Γ := by
  have hfwd : ∀ {a : PSL(2, ℝ)}, a ∈ autAxes Γ → a • limitSet Γ ⊆ limitSet Γ := by
    intro a ha x hx; obtain ⟨ξ, hξ, rfl⟩ := hx
    have hsub : {ζ : OnePoint ℝ | ∃ h ∈ Γ, ∃ hh : IsHyperbolic h,
        ζ = attractingFixedPoint hh} ⊆ (a⁻¹ • limitSet Γ) := by
      rintro ζ ⟨h, hh_mem, hh_hyp, rfl⟩
      rw [Set.mem_smul_set_iff_inv_smul_mem, inv_inv]
      obtain ⟨h', hh'_hyp, hh'_mem, hL'⟩ :=
        (mem_autAxes_iff_forall.mp ha _).mpr ⟨h, hh_hyp, hh_mem, rfl⟩
      have hcl : (onePointCayleyEquiv (a • attractingFixedPoint hh_hyp) : ℂ) ∈
          closure (cayleyEmbed '' Set.range (geodesicLine (hyperbolicAxis hh'_hyp))) ∩
            Metric.sphere (0 : ℂ) 1 := by
        rw [← hL']; refine ⟨?_, (onePointCayleyEquiv _).property⟩
        have hmem_ax : (onePointCayleyEquiv (attractingFixedPoint hh_hyp) : ℂ) ∈
            closure (cayleyEmbed '' Set.range (geodesicLine (hyperbolicAxis hh_hyp))) ∩
              Metric.sphere (0 : ℂ) 1 := by
          rw [closure_cayleyEmbed_range_geodesicLine_inter_sphere, hyperbolicAxis_smul_infty]
          exact Set.mem_insert_of_mem _ rfl
        exact (mem_closure_cayleyEmbed_smul_iff a _ _).mpr hmem_ax.1
      rw [closure_cayleyEmbed_range_geodesicLine_inter_sphere, hyperbolicAxis_smul_zero,
        hyperbolicAxis_smul_infty, Set.mem_insert_iff, Set.mem_singleton_iff] at hcl
      rcases hcl with h1 | h2
      · exact (onePointCayleyEquiv.injective (Subtype.ext h1)) ▸
          repellingFixedPoint_mem_limitSet hh'_mem hh'_hyp
      · exact (onePointCayleyEquiv.injective (Subtype.ext h2)) ▸
          attractingFixedPoint_mem_limitSet hh'_mem hh'_hyp
    have hpre : a⁻¹ • limitSet Γ = (fun ξ : OnePoint ℝ ↦ a • ξ) ⁻¹' limitSet Γ := by
      ext ξ; rw [Set.mem_smul_set_iff_inv_smul_mem, inv_inv]; rfl
    have hξ' := (closure_minimal (hpre ▸ hsub) ((isClosed_limitSet Γ).preimage
      (continuous_psl_smul_onePoint a))) (limitSet_eq_closure_hyperbolicFixedPoints hΓ ▸ hξ)
    rwa [← hpre, Set.mem_smul_set_iff_inv_smul_mem, inv_inv] at hξ'
  exact subset_antisymm (hfwd hg) fun ξ hξ ↦
    ⟨g⁻¹ • ξ, hfwd ((autAxes Γ).inv_mem hg) ⟨ξ, hξ, rfl⟩, smul_inv_smul g ξ⟩

/-- The commensurator of `Γ` in `PSL(2, ℝ)` is contained in `autAxes Γ`. -/
theorem commensurator_le_autAxes (Γ : Subgroup PSL(2, ℝ)) :
    Subgroup.Commensurable.commensurator Γ ≤ autAxes Γ := by
  intro g hg
  rw [Subgroup.Commensurable.commensurator_mem_iff] at hg
  have hconj_eq : ConjAct.toConjAct g • Γ = MulAut.conj g • Γ := Subgroup.ext fun x ↦ by
    have h_inv : (MulAut.conj g)⁻¹ x = g⁻¹ * x * g :=
      (MulAut.conj g).injective (by simp [MulAut.conj_apply, mul_assoc])
    simp [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def, MulAut.smul_def, h_inv]
  rw [mem_autAxes_iff, ← axisSet_conj g Γ]
  exact isIsoaxial_of_commensurable (hconj_eq ▸ hg)

/-! ### 5. Convex Hull of the Limit Set and Convex-Cocompactness -/

/-- The **convex hull of the limit set** of `Γ ≤ PSL(2, ℝ)` in `ℍ`: the closed geodesic convex
hull of all geodesic lines in `ℍ` with both ideal endpoints in `limitSet Γ`. -/
def convexHullLimitSet (Γ : Subgroup PSL(2, ℝ)) : Set ℍ :=
  Metric.closedGeodesicConvexHull
    (⋃ (k : PSL(2, ℝ))
      (_ : k • ((0 : ℝ) : OnePoint ℝ) ∈ limitSet Γ ∧ k • (∞ : OnePoint ℝ) ∈ limitSet Γ),
      Set.range (geodesicLine k))

/-- Definitional unfolding of `PaperLib.Fuchsian.convexHullLimitSet`. -/
theorem convexHullLimitSet_def (Γ : Subgroup PSL(2, ℝ)) :
    convexHullLimitSet Γ =
      Metric.closedGeodesicConvexHull
        (⋃ (k : PSL(2, ℝ))
          (_ : k • ((0 : ℝ) : OnePoint ℝ) ∈ limitSet Γ ∧ k • (∞ : OnePoint ℝ) ∈ limitSet Γ),
          Set.range (geodesicLine k)) := by
  rfl

/-- `convexHullLimitSet Γ` is closed in `ℍ`. -/
theorem isClosed_convexHullLimitSet (Γ : Subgroup PSL(2, ℝ)) : IsClosed (convexHullLimitSet Γ) :=
  Metric.isClosed_closedGeodesicConvexHull _

/-- `convexHullLimitSet Γ` is geodesically convex in `ℍ`. -/
theorem isGeodesicallyConvex_convexHullLimitSet (Γ : Subgroup PSL(2, ℝ)) :
    Metric.IsGeodesicallyConvex (convexHullLimitSet Γ) :=
  Metric.isGeodesicallyConvex_closedGeodesicConvexHull _

/-- Every geodesic line whose endpoints lie in `limitSet Γ` is contained in
`convexHullLimitSet Γ`. -/
theorem range_geodesicLine_subset_convexHullLimitSet {Γ : Subgroup PSL(2, ℝ)} {k : PSL(2, ℝ)}
    (h0 : k • ((0 : ℝ) : OnePoint ℝ) ∈ limitSet Γ) (hi : k • (∞ : OnePoint ℝ) ∈ limitSet Γ) :
    Set.range (geodesicLine k) ⊆ convexHullLimitSet Γ :=
  (Set.subset_iUnion₂ (s := fun k _ ↦ Set.range (geodesicLine k)) k ⟨h0, hi⟩).trans
    (Metric.subset_closedGeodesicConvexHull _)

/-- Every hyperbolic axis `L ∈ axisSet Γ` is contained in `convexHullLimitSet Γ`. -/
theorem axis_subset_convexHullLimitSet {Γ : Subgroup PSL(2, ℝ)} {L : Set ℍ}
    (hL : L ∈ axisSet Γ) : L ⊆ convexHullLimitSet Γ := by
  obtain ⟨g, hg_hyp, hg_mem, rfl⟩ := hL
  refine range_geodesicLine_subset_convexHullLimitSet ?_ ?_
  · rw [hyperbolicAxis_smul_zero]; exact repellingFixedPoint_mem_limitSet hg_mem hg_hyp
  · rw [hyperbolicAxis_smul_infty]; exact attractingFixedPoint_mem_limitSet hg_mem hg_hyp

/-- Every non-elementary subgroup has nonempty `convexHullLimitSet Γ`. -/
theorem nonempty_convexHullLimitSet_of_isNonElementary {Γ : Subgroup PSL(2, ℝ)}
    (hΓ : IsNonElementary Γ) : (convexHullLimitSet Γ).Nonempty := by
  obtain ⟨L, g, hg_hyp, hg_mem, rfl⟩ := nonempty_axisSet_of_isNonElementary hΓ
  exact ⟨geodesicLine (hyperbolicAxis hg_hyp) 0,
    axis_subset_convexHullLimitSet ⟨g, hg_hyp, hg_mem, rfl⟩ ⟨0, rfl⟩⟩

/-- Minimality of `convexHullLimitSet Γ`. -/
theorem convexHullLimitSet_min {Γ : Subgroup PSL(2, ℝ)} {C : Set ℍ} (hC : IsClosed C)
    (hconv : Metric.IsGeodesicallyConvex C)
    (hsub : ∀ k : PSL(2, ℝ), k • ((0 : ℝ) : OnePoint ℝ) ∈ limitSet Γ →
      k • (∞ : OnePoint ℝ) ∈ limitSet Γ → Set.range (geodesicLine k) ⊆ C) :
    convexHullLimitSet Γ ⊆ C :=
  Metric.closedGeodesicConvexHull_min hC hconv (Set.iUnion₂_subset fun k hk ↦ hsub k hk.1 hk.2)

private lemma geodesicSegment_subset_of_isGeodesicallyConvex {C : Set ℍ}
    (hconv : Metric.IsGeodesicallyConvex C) {x y : ℍ} (hx : x ∈ C) (hy : y ∈ C) :
    geodesicSegment x y ⊆ C := by
  rw [Metric.isGeodesicallyConvex_iff] at hconv; intro u hu
  obtain ⟨s, hs, rfl⟩ := (mem_geodesicSegment_iff _ _ _).mp hu
  rcases eq_or_ne x y with rfl | hxy
  · have hs0 : s = 0 := le_antisymm (hs.2.trans_eq (dist_self x)) hs.1
    simpa [hs0, geodesicLine_geodesicBetween_zero] using hx
  · have hd : 0 < dist x y := dist_pos.mpr hxy
    have hγ : TauCeti.IsGeodesicSegment
        (fun t ↦ geodesicLine (geodesicBetween x y) (t * dist x y)) x y :=
      ⟨by simp [geodesicLine_geodesicBetween_zero], by simp [geodesicLine_geodesicBetween_dist],
        fun s _ t _ ↦ by rw [dist_geodesicLine, ← sub_mul, abs_mul, abs_of_nonneg dist_nonneg]⟩
    simpa [div_mul_cancel₀ _ hd.ne'] using
      hconv hγ hx hy (s / dist x y) ⟨div_nonneg hs.1 hd.le, (div_le_one hd).mpr hs.2⟩

private lemma norm_sq_and_im_sl_smul_I (A : SL(2, ℝ)) :
    0 < A 1 0 ^ 2 + A 1 1 ^ 2 ∧
      ‖(((A : PSL(2, ℝ)) • UpperHalfPlane.I : ℍ) : ℂ)‖ ^ 2 =
        (A 0 0 ^ 2 + A 0 1 ^ 2) / (A 1 0 ^ 2 + A 1 1 ^ 2) ∧
      ((A : PSL(2, ℝ)) • UpperHalfPlane.I).im = 1 / (A 1 0 ^ 2 + A 1 1 ^ 2) := by
  let a := A 0 0; let b := A 0 1; let c := A 1 0; let d := A 1 1
  have hdet : a * d - b * c = 1 := by rw [← Matrix.det_fin_two]; exact A.det_coe
  have hpos : 0 < c ^ 2 + d ^ 2 := by
    by_contra hle; push Not at hle
    have hc : c = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg d])
    have hd : d = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg c])
    rw [hc, hd] at hdet; norm_num at hdet
  have hcoe : (((A : PSL(2, ℝ)) • UpperHalfPlane.I : ℍ) : ℂ) =
      ((a : ℂ) * Complex.I + (b : ℂ)) / ((c : ℂ) * Complex.I + (d : ℂ)) := by
    rw [UpperHalfPlane.pslMk_smul]; simpa [a, b, c, d, Algebra.algebraMap_self] using
      UpperHalfPlane.coe_specialLinearGroup_apply A UpperHalfPlane.I
  refine ⟨hpos, ?_, ?_⟩
  · rw [hcoe, norm_div, div_pow, Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, add_zero, zero_add]; ring
  · rw [← UpperHalfPlane.coe_im, hcoe, Complex.div_im]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.normSq_apply, mul_zero, mul_one,
      sub_zero, add_zero, zero_add]
    rw [← sub_div, show d * d + c * c = c ^ 2 + d ^ 2 by ring, hdet]

private lemma sl_im_inv_gt {a b c d S c₀ r : ℝ} (hdet : a * d - b * c = 1)
    (hSab : a ^ 2 + b ^ 2 = S) (hScd : c ^ 2 + d ^ 2 = S) (hS_pos : 0 < S)
    (hc_lt : c₀ < 1) (hr_pos : 0 < r) (hr_le : r ≤ 1 / 4) (hr_le_c : r ≤ (1 - c₀) / 4)
    (hb : b ^ 2 < r ^ 2 * S) (hc : c ^ 2 < r ^ 2 * S) : c₀ < 1 / S := by
  by_cases hS1 : S ≤ 1
  · exact lt_of_lt_of_le hc_lt ((le_div_iff₀ hS_pos).mpr (by linarith))
  · push Not at hS1
    have hid_alg : S * (S - b ^ 2 - c ^ 2) = 1 + 2 * b * c := calc
      S * (S - b ^ 2 - c ^ 2) = (S - b ^ 2) * (S - c ^ 2) - b ^ 2 * c ^ 2 := by ring
      _ = a ^ 2 * d ^ 2 - b ^ 2 * c ^ 2 := by
        rw [show S - b ^ 2 = a ^ 2 by linarith, show S - c ^ 2 = d ^ 2 by linarith]
      _ = (a * d - b * c) * (a * d + b * c) := by ring
      _ = 1 + 2 * b * c := by rw [hdet, show a * d + b * c = 1 + 2 * b * c by linarith]; ring
    have hbc : 2 * b * c < 2 * r ^ 2 * S := by nlinarith [sq_nonneg (b - c)]
    have hS_bd : (1 - 2 * r ^ 2) * S ^ 2 < 1 + 2 * r ^ 2 * S := by
      have hlt : S * (S - 2 * r ^ 2 * S) < S * (S - b ^ 2 - c ^ 2) :=
        mul_lt_mul_of_pos_left (by linarith) hS_pos
      linarith [show S * (S - 2 * r ^ 2 * S) = (1 - 2 * r ^ 2) * S ^ 2 by ring]
    have hr2_lt : r ^ 2 < r := by nlinarith
    have hlt1 : (1 - 2 * r ^ 2) * S < (1 - 2 * r ^ 2) * S ^ 2 :=
      mul_lt_mul_of_pos_left (by nlinarith) (by nlinarith)
    have h14 : (1 - 4 * r ^ 2) * S < 1 := by linarith
    exact (lt_div_iff₀ hS_pos).mpr
      ((mul_lt_mul_of_pos_right (by linarith) hS_pos).trans h14)

private lemma upperHalfPlane_I_mem_of_isClosed_isGeodesicallyConvex {C : Set ℍ}
    (hC_cl : IsClosed C) (hC_conv : Metric.IsGeodesicallyConvex C)
    (hneg : (-1 : ℂ) ∈ closure (cayleyEmbed '' C))
    (hpos : (1 : ℂ) ∈ closure (cayleyEmbed '' C)) : UpperHalfPlane.I ∈ C := by
  rw [← hC_cl.closure_eq, Metric.mem_closure_iff]; intro ε hε
  let c : ℝ := 1 / Real.cosh ε
  have hcosh_gt : 1 < Real.cosh ε := by
    rw [← Real.cosh_zero, Real.cosh_lt_cosh, abs_zero, abs_of_pos hε]; exact hε
  have hc_lt : c < 1 := (div_lt_one (Real.cosh_pos ε)).mpr hcosh_gt
  let r : ℝ := min (1 / 4) ((1 - c) / 4)
  have hr_pos : 0 < r := lt_min (by norm_num) (by linarith)
  have hr_le : r ≤ 1 / 4 := min_le_left _ _; have hr_le_c : r ≤ (1 - c) / 4 := min_le_right _ _
  let R : ℝ := r⁻¹
  have hR_gt : 2 < R := (lt_inv_comm₀ (by norm_num) hr_pos).mpr (by linarith)
  obtain ⟨_, ⟨u, huC, rfl⟩, hu_dist⟩ := Metric.mem_closure_iff.mp hneg (min (1 / 2) (r / 2))
    (lt_min (by norm_num) (half_pos hr_pos))
  obtain ⟨_, ⟨v, hvC, rfl⟩, hv_dist⟩ := Metric.mem_closure_iff.mp hpos (min (1 / 2) (1 / R))
    (lt_min (by norm_num) (by positivity))
  have hwu : ∀ z : ℍ, ‖(z : ℂ)‖ * ‖1 - cayleyEmbed z‖ = ‖1 + cayleyEmbed z‖ := fun z ↦ by
    have hzI : (z : ℂ) + Complex.I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg z.im_pos.le
    simpa [norm_mul, Complex.norm_I] using congrArg norm
      (show (z : ℂ) * (1 - cayleyEmbed z) = Complex.I * (1 + cayleyEmbed z) by
        rw [cayleyEmbed_apply, coe_cayleyBallHomeomorph]; field_simp [hzI]; ring)
  have hu_norm : ‖(u : ℂ)‖ < r := by
    have hd : ‖cayleyEmbed u + 1‖ < min (1 / 2) (r / 2) := by
      simpa [Complex.dist_eq, dist_comm, sub_eq_add_neg] using hu_dist
    have h1m : 1 < ‖1 - cayleyEmbed u‖ := by
      have ht := norm_le_norm_sub_add (2 : ℂ) (1 - cayleyEmbed u)
      rw [show (2 : ℂ) - (1 - cayleyEmbed u) = cayleyEmbed u + 1 by ring, Complex.norm_ofNat] at ht
      linarith [hd.trans_le (min_le_left _ _)]
    have hnum : ‖1 + cayleyEmbed u‖ < r / 2 := by
      rw [add_comm]; exact hd.trans_le (min_le_right _ _)
    nlinarith [hwu u, norm_nonneg (u : ℂ)]
  have hv_norm : R < ‖(v : ℂ)‖ := by
    have hd : ‖1 - cayleyEmbed v‖ < min (1 / 2) (1 / R) := by simpa [Complex.dist_eq] using hv_dist
    have h1p : 1 < ‖1 + cayleyEmbed v‖ := by
      have ht := norm_le_norm_sub_add (2 : ℂ) (1 + cayleyEmbed v)
      rw [show (2 : ℂ) - (1 + cayleyEmbed v) = 1 - cayleyEmbed v by ring, Complex.norm_ofNat] at ht
      linarith [hd.trans_le (min_le_left _ _)]
    have h1m_lt : ‖1 - cayleyEmbed v‖ < r := by
      simpa [R, one_div] using hd.trans_le (min_le_right _ _)
    rw [show R = 1 / r from (one_div r).symm, div_lt_iff₀ hr_pos]; nlinarith [hwu v,
      norm_nonneg (v : ℂ)]
  let g : PSL(2, ℝ) := geodesicBetween u v; let L : ℝ := dist u v
  have hL_pos : 0 < L := dist_pos.mpr fun h ↦ by rw [h] at hu_norm; linarith [hr_le, hR_gt]
  have hiv : (1 : ℝ) ∈ (fun t ↦ ‖(geodesicLine g t : ℂ)‖ ^ 2) '' Ioo 0 L :=
    intermediate_value_Ioo hL_pos.le (((continuous_norm.comp (UpperHalfPlane.continuous_coe.comp
        (isometry_geodesicLine g).continuous)).pow 2).continuousOn)
      ⟨by simp only [Pi.pow_apply, Function.comp_apply]
          rw [show geodesicLine g 0 = u from geodesicLine_geodesicBetween_zero u v]
          nlinarith [hu_norm.trans_le (by linarith : r ≤ 1), norm_nonneg (u : ℂ)],
       by simp only [Pi.pow_apply, Function.comp_apply]
          rw [show geodesicLine g L = v from geodesicLine_geodesicBetween_dist u v]
          nlinarith [lt_trans (by linarith : (1 : ℝ) < R) hv_norm, norm_nonneg (v : ℂ)]⟩
  obtain ⟨t₀, ht₀, hφt₀⟩ := hiv
  let z₀ : ℍ := geodesicLine g t₀
  have hz₀_mem : z₀ ∈ C := geodesicSegment_subset_of_isGeodesicallyConvex hC_conv huC hvC
    ((mem_geodesicSegment_iff _ _ _).mpr ⟨t₀, Ioo_subset_Icc_self ht₀, rfl⟩)
  have hz₀_norm : ‖(z₀ : ℂ)‖ = 1 := by
    have : ‖(z₀ : ℂ)‖ ^ 2 = 1 := hφt₀; nlinarith [norm_nonneg (z₀ : ℂ)]
  obtain ⟨A', hA'⟩ := QuotientGroup.mk_surjective (g * ((dilation t₀ : SL(2, ℝ)) : PSL(2, ℝ)))
  have hz₀_eq : z₀ = (A' : PSL(2, ℝ)) • UpperHalfPlane.I := by
    dsimp only [z₀]; rw [← add_zero t₀, ← geodesicLine_mul_dilation, ← hA', geodesicLine_zero]
  have hu_eq : u = ((A' * dilation (-t₀) : SL(2, ℝ)) : PSL(2, ℝ)) • UpperHalfPlane.I := by
    rw [QuotientGroup.mk_mul, hA', mul_assoc, ← QuotientGroup.mk_mul,
      ← Matrix.SpecialLinearGroup.dilation_add, add_neg_cancel,
      Matrix.SpecialLinearGroup.dilation_zero, QuotientGroup.mk_one, mul_one,
      ← geodesicLine_zero, geodesicLine_geodesicBetween_zero]
  have hv_eq : v = ((A' * dilation (L - t₀) : SL(2, ℝ)) : PSL(2, ℝ)) • UpperHalfPlane.I := by
    rw [QuotientGroup.mk_mul, hA', mul_assoc, ← QuotientGroup.mk_mul,
      ← Matrix.SpecialLinearGroup.dilation_add, add_sub_cancel,
      ← geodesicLine_zero, geodesicLine_mul_dilation, add_zero, geodesicLine_geodesicBetween_dist]
  obtain ⟨hS_pos, hnormA', himA'⟩ := norm_sq_and_im_sl_smul_I A'
  let a' := A' 0 0; let b' := A' 0 1; let c' := A' 1 0; let d' := A' 1 1; let S : ℝ :=
    c' ^ 2 + d' ^ 2
  have hSab : a' ^ 2 + b' ^ 2 = S := by
    rw [← hz₀_eq, hz₀_norm, one_pow, eq_comm,
      div_eq_one_iff_eq hS_pos.ne'] at hnormA'; exact hnormA'
  have hdet : a' * d' - b' * c' = 1 := by rw [← Matrix.det_fin_two]; exact A'.det_coe
  have hAdil : ∀ s : ℝ, 0 < c' ^ 2 * Real.exp s + d' ^ 2 * Real.exp (-s) ∧
      ‖((((A' * dilation s : SL(2, ℝ)) : PSL(2, ℝ)) • UpperHalfPlane.I : ℍ) : ℂ)‖ ^ 2 =
        (a' ^ 2 * Real.exp s + b' ^ 2 * Real.exp (-s)) /
          (c' ^ 2 * Real.exp s + d' ^ 2 * Real.exp (-s)) := fun s ↦ by
    obtain ⟨hp, hn, _⟩ := norm_sq_and_im_sl_smul_I (A' * dilation s)
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.SpecialLinearGroup.coe_dilation, Matrix.of_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, zero_add, mul_pow,
      ← Real.exp_natCast_mul, Nat.cast_ofNat] at hp hn
    rw [show (2 : ℝ) * (s / 2) = s by ring, show (2 : ℝ) * -(s / 2) = -s by ring] at hp hn
    exact ⟨hp, hn⟩
  have hb'_sq : b' ^ 2 < r ^ 2 * S := by
    obtain ⟨hden, hnorm_u⟩ := hAdil (-t₀)
    have hu2 : ‖(u : ℂ)‖ ^ 2 < r ^ 2 := by nlinarith [norm_nonneg (u : ℂ)]
    rw [hu_eq, hnorm_u, div_lt_iff₀ hden] at hu2
    have hexp : Real.exp (-t₀) ≤ Real.exp t₀ := Real.exp_le_exp.mpr (by linarith [ht₀.1])
    have hden' : c' ^ 2 * Real.exp (-t₀) + d' ^ 2 * Real.exp (- -t₀) ≤ S * Real.exp t₀ := by
      rw [neg_neg, show S * Real.exp t₀ = c' ^ 2 * Real.exp t₀ + d' ^ 2 * Real.exp t₀ by
        dsimp only [S]; ring]
      exact add_le_add (mul_le_mul_of_nonneg_left hexp (sq_nonneg c')) le_rfl
    have hnum' : b' ^ 2 * Real.exp t₀ ≤ a' ^ 2 * Real.exp (-t₀) + b' ^ 2 * Real.exp (- -t₀) := by
      rw [neg_neg]; exact le_add_of_nonneg_left (mul_nonneg (sq_nonneg a') (Real.exp_pos _).le)
    exact lt_of_mul_lt_mul_right (((hnum'.trans_lt hu2).trans_le
      (mul_le_mul_of_nonneg_left hden' (sq_nonneg r))).trans_eq (by ring)) (Real.exp_pos t₀).le
  have hc'_sq : c' ^ 2 < r ^ 2 * S := by
    obtain ⟨hden, hnorm_v⟩ := hAdil (L - t₀)
    have hv2 : R ^ 2 < ‖(v : ℂ)‖ ^ 2 := by nlinarith [hR_gt]
    rw [hv_eq, hnorm_v, lt_div_iff₀ hden] at hv2
    have hexp : Real.exp (-(L - t₀)) ≤ Real.exp (L - t₀) :=
      Real.exp_le_exp.mpr (by linarith [ht₀.2])
    have h1 : a' ^ 2 * Real.exp (L - t₀) + b' ^ 2 * Real.exp (-(L - t₀)) ≤
      S * Real.exp (L - t₀) := by
      rw [← hSab, add_mul]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hexp (sq_nonneg b'))
    have h2 : R ^ 2 * c' ^ 2 * Real.exp (L - t₀) ≤
        R ^ 2 * (c' ^ 2 * Real.exp (L - t₀) + d' ^ 2 * Real.exp (-(L - t₀))) := by
      rw [mul_assoc, mul_le_mul_iff_right₀ (by positivity)]
      exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg d') (Real.exp_pos _).le)
    have h3 : R ^ 2 * c' ^ 2 < S :=
      lt_of_mul_lt_mul_right ((h2.trans_lt hv2).trans_le h1) (Real.exp_pos (L - t₀)).le
    have h4 := mul_lt_mul_of_pos_left h3 (sq_pos_iff.mpr hr_pos.ne')
    rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr_pos.ne', one_pow, one_mul] at h4
  have him_gt : c < z₀.im := by
    rw [hz₀_eq, himA']
    exact sl_im_inv_gt hdet hSab rfl hS_pos hc_lt hr_pos hr_le hr_le_c hb'_sq hc'_sq
  refine ⟨z₀, hz₀_mem, ?_⟩
  suffices hcosh_lt : Real.cosh (dist UpperHalfPlane.I z₀) < Real.cosh ε by
    rwa [Real.cosh_lt_cosh, abs_of_nonneg dist_nonneg, abs_of_pos hε] at hcosh_lt
  have hcosh_eq : Real.cosh (dist z₀ UpperHalfPlane.I) = 1 / z₀.im := by
    rw [UpperHalfPlane.cosh_dist']
    have hre2 : z₀.re ^ 2 + z₀.im ^ 2 = 1 := by
      have := Complex.sq_norm (z₀ : ℂ)
      rw [hz₀_norm, one_pow, Complex.normSq_apply] at this; simpa [← sq] using this.symm
    simp only [UpperHalfPlane.I_re, UpperHalfPlane.I_im, sub_zero, mul_one]
    field_simp [z₀.im_pos.ne']; linarith
  rw [dist_comm, hcosh_eq]
  exact (div_lt_iff₀ z₀.im_pos).mpr (by have := (div_lt_iff₀ (Real.cosh_pos ε)).mp him_gt; linarith)

private lemma geodesicLine_one_mem_of_isClosed_isGeodesicallyConvex {C : Set ℍ}
    (hC_cl : IsClosed C) (hC_conv : Metric.IsGeodesicallyConvex C)
    (hneg : (-1 : ℂ) ∈ closure (cayleyEmbed '' C))
    (hpos : (1 : ℂ) ∈ closure (cayleyEmbed '' C)) (t : ℝ) :
    geodesicLine (1 : PSL(2, ℝ)) t ∈ C := by
  let d : PSL(2, ℝ) := ((dilation (-t) : SL(2, ℝ)) : PSL(2, ℝ))
  have hd_neg : (-1 : ℂ) ∈ closure (cayleyEmbed '' (d • C)) := by
    rw [← coe_onePointCayleyEquiv_zero, ← dilation_smul_zero (-t)]
    exact (mem_closure_cayleyEmbed_smul_iff d C _).mpr
      (by simpa [coe_onePointCayleyEquiv_zero] using hneg)
  have hd_pos : (1 : ℂ) ∈ closure (cayleyEmbed '' (d • C)) := by
    rw [← coe_onePointCayleyEquiv_infty, ← dilation_smul_infty (-t)]
    exact (mem_closure_cayleyEmbed_smul_iff d C _).mpr
      (by simpa [coe_onePointCayleyEquiv_infty] using hpos)
  have hI_eq : d⁻¹ • UpperHalfPlane.I = geodesicLine (1 : PSL(2, ℝ)) t := by
    rw [show d⁻¹ = ((dilation t : SL(2, ℝ)) : PSL(2, ℝ)) by
      dsimp only [d]; rw [← QuotientGroup.mk_inv, Matrix.SpecialLinearGroup.dilation_inv, neg_neg],
      UpperHalfPlane.pslMk_smul, ← geodesicLine_one_eq_dilation_smul_I]
  rw [← hI_eq]
  exact Set.mem_smul_set_iff_inv_smul_mem.mp (upperHalfPlane_I_mem_of_isClosed_isGeodesicallyConvex
    ((isometry_smul ℍ d).isClosedEmbedding.isClosed_iff_image_isClosed.mp hC_cl)
    (show Metric.IsGeodesicallyConvex (d • C) from
      Metric.isGeodesicallyConvex_isometryEquiv_image ⟨MulAction.toPerm d,
        isometry_smul ℍ d⟩ hC_conv)
    hd_neg hd_pos)

/-- Every nonempty, closed, geodesically convex, `Γ`-invariant subset of `ℍ` contains
`convexHullLimitSet Γ`. -/
theorem convexHullLimitSet_subset_of_isClosed_isGeodesicallyConvex
    {Γ : Subgroup PSL(2, ℝ)} {C : Set ℍ} (hC_ne : C.Nonempty) (hC_cl : IsClosed C)
    (hC_conv : Metric.IsGeodesicallyConvex C) (hC_inv : ∀ γ ∈ Γ, γ • C = C) :
    convexHullLimitSet Γ ⊆ C := by
  refine convexHullLimitSet_min hC_cl hC_conv fun k hk0 hki ↦ ?_
  obtain ⟨z₀, hz₀⟩ := hC_ne
  have horb_sub : k⁻¹ • MulAction.orbit Γ z₀ ⊆ k⁻¹ • C := Set.smul_set_mono <| by
    rintro _ ⟨⟨γ, hγ⟩, rfl⟩
    change (γ : PSL(2, ℝ)) • z₀ ∈ C; rw [← hC_inv γ hγ]; exact Set.smul_mem_smul_set hz₀
  have hcl0 : (-1 : ℂ) ∈ closure (cayleyEmbed '' (k⁻¹ • C)) := by
    have hsm := (mem_closure_cayleyEmbed_smul_iff k⁻¹ (MulAction.orbit Γ z₀)
      (k • ((0 : ℝ) : OnePoint ℝ))).mpr ((mem_limitSet_iff_mem_closure_orbit Γ z₀ _).mp hk0)
    rw [inv_smul_smul, coe_onePointCayleyEquiv_zero] at hsm
    exact closure_mono (Set.image_mono horb_sub) hsm
  have hcli : (1 : ℂ) ∈ closure (cayleyEmbed '' (k⁻¹ • C)) := by
    have hsm := (mem_closure_cayleyEmbed_smul_iff k⁻¹ (MulAction.orbit Γ z₀)
      (k • (∞ : OnePoint ℝ))).mpr ((mem_limitSet_iff_mem_closure_orbit Γ z₀ _).mp hki)
    rw [inv_smul_smul, coe_onePointCayleyEquiv_infty] at hsm
    exact closure_mono (Set.image_mono horb_sub) hsm
  rintro _ ⟨t, rfl⟩
  have ht := geodesicLine_one_mem_of_isClosed_isGeodesicallyConvex
    ((isometry_smul ℍ k⁻¹).isClosedEmbedding.isClosed_iff_image_isClosed.mp hC_cl)
    (show Metric.IsGeodesicallyConvex (k⁻¹ • C) from
      Metric.isGeodesicallyConvex_isometryEquiv_image ⟨MulAction.toPerm k⁻¹, isometry_smul ℍ k⁻¹⟩
        hC_conv) hcl0 hcli t
  change geodesicLine (1 : PSL(2, ℝ)) t ∈ k⁻¹ • C at ht
  rw [Set.mem_smul_set_iff_inv_smul_mem, inv_inv] at ht
  rw [smul_geodesicLine, mul_one] at ht; exact ht

private lemma smul_convexHullLimitSet_of_smul_limitSet {Γ : Subgroup PSL(2, ℝ)} {g : PSL(2, ℝ)}
    (hlim : g • limitSet Γ = limitSet Γ) :
    g • convexHullLimitSet Γ = convexHullLimitSet Γ := by
  rw [convexHullLimitSet_def, Metric.smul_closedGeodesicConvexHull]
  congr 1; ext z; simp only [Set.mem_smul_set, Set.mem_iUnion, exists_prop]
  refine ⟨fun ⟨_, ⟨k, ⟨hk0, hki⟩, hk_mem⟩, heq⟩ ↦ ⟨g * k,
      ⟨by rw [mul_smul, ← hlim]; exact Set.smul_mem_smul_set hk0,
       by rw [mul_smul, ← hlim]; exact Set.smul_mem_smul_set hki⟩,
      by rw [← heq, ← smul_range_geodesicLine]; exact Set.smul_mem_smul_set hk_mem⟩,
    fun ⟨k, ⟨hk0, hki⟩, hz⟩ ↦ ⟨g⁻¹ • z, ⟨g⁻¹ * k,
      ⟨by rw [mul_smul, ← Set.mem_smul_set_iff_inv_smul_mem, hlim]; exact hk0,
       by rw [mul_smul, ← Set.mem_smul_set_iff_inv_smul_mem, hlim]; exact hki⟩,
      by rw [← smul_range_geodesicLine]; exact Set.smul_mem_smul_set hz⟩, smul_inv_smul g z⟩⟩

/-- `convexHullLimitSet Γ` is `Γ`-invariant. -/
theorem smul_convexHullLimitSet_eq {Γ : Subgroup PSL(2, ℝ)} {γ : PSL(2, ℝ)} (hγ : γ ∈ Γ) :
    γ • convexHullLimitSet Γ = convexHullLimitSet Γ :=
  smul_convexHullLimitSet_of_smul_limitSet (smul_limitSet_eq hγ)

/-- For non-elementary `Γ`, `convexHullLimitSet Γ` is `autAxes Γ`-invariant. -/
theorem smul_convexHullLimitSet_eq_of_mem_autAxes {Γ : Subgroup PSL(2, ℝ)}
    (hΓ : IsNonElementary Γ) {g : PSL(2, ℝ)} (hg : g ∈ autAxes Γ) :
    g • convexHullLimitSet Γ = convexHullLimitSet Γ :=
  smul_convexHullLimitSet_of_smul_limitSet (smul_limitSet_eq_of_mem_autAxes hΓ hg)

/-- Conjugation equivariance of `PaperLib.Fuchsian.convexHullLimitSet`. -/
@[simp, grind =]
theorem convexHullLimitSet_conj (g : PSL(2, ℝ)) (Γ : Subgroup PSL(2, ℝ)) :
    convexHullLimitSet (ConjAct.toConjAct g • Γ) = g • convexHullLimitSet Γ := by
  rw [convexHullLimitSet_def, convexHullLimitSet_def, Metric.smul_closedGeodesicConvexHull]
  congr 1; ext z; simp only [Set.mem_smul_set, Set.mem_iUnion, exists_prop, limitSet_conj]
  refine ⟨fun ⟨k, ⟨⟨y0, hy0, h0⟩, ⟨yi, hyi, hi⟩⟩, hz⟩ ↦ ⟨g⁻¹ • z, ⟨g⁻¹ * k,
      ⟨by rw [mul_smul, ← h0, inv_smul_smul]; exact hy0,
       by rw [mul_smul, ← hi, inv_smul_smul]; exact hyi⟩,
      by rw [← smul_range_geodesicLine]; exact Set.smul_mem_smul_set hz⟩, smul_inv_smul g z⟩,
    fun ⟨_, ⟨k, ⟨hk0, hki⟩, hz⟩, heq⟩ ↦ ⟨g * k,
      ⟨by rw [mul_smul]; exact Set.smul_mem_smul_set hk0,
       by rw [mul_smul]; exact Set.smul_mem_smul_set hki⟩,
      by rw [← heq, ← smul_range_geodesicLine]; exact Set.smul_mem_smul_set hz⟩⟩

/-- A subgroup `Γ ≤ PSL(2, ℝ)` is **convex-cocompact** if it is discrete and admits a nonempty,
closed, geodesically convex, `Γ`-invariant subset `C ⊆ ℍ` on which `Γ` acts cocompactly. -/
def IsConvexCocompact (Γ : Subgroup PSL(2, ℝ)) : Prop :=
  DiscreteTopology Γ ∧ ∃ C : Set ℍ, C.Nonempty ∧ IsClosed C ∧ Metric.IsGeodesicallyConvex C ∧
    (∀ γ ∈ Γ, γ • C = C) ∧ ∃ K : Set ℍ, IsCompact K ∧ C ⊆ ⋃ γ : Γ, γ • K

/-- Definitional unfolding of `PaperLib.Fuchsian.IsConvexCocompact`. -/
lemma isConvexCocompact_def (Γ : Subgroup PSL(2, ℝ)) :
    IsConvexCocompact Γ ↔ DiscreteTopology Γ ∧ ∃ C : Set ℍ, C.Nonempty ∧ IsClosed C ∧
      Metric.IsGeodesicallyConvex C ∧ (∀ γ ∈ Γ, γ • C = C) ∧
        ∃ K : Set ℍ, IsCompact K ∧ C ⊆ ⋃ γ : Γ, γ • K := Iff.rfl

/-- Characterization of `PaperLib.Fuchsian.IsConvexCocompact`. -/
theorem isConvexCocompact_iff {Γ : Subgroup PSL(2, ℝ)} :
    IsConvexCocompact Γ ↔ DiscreteTopology Γ ∧ ∃ C : Set ℍ, C.Nonempty ∧ IsClosed C ∧
      Metric.IsGeodesicallyConvex C ∧ (∀ γ ∈ Γ, γ • C = C) ∧
        ∃ K : Set ℍ, IsCompact K ∧ C ⊆ ⋃ γ : Γ, γ • K := Iff.rfl

/-- A convex-cocompact subgroup is discrete. -/
theorem IsConvexCocompact.discreteTopology {Γ : Subgroup PSL(2, ℝ)} (hΓ : IsConvexCocompact Γ) :
    DiscreteTopology Γ := hΓ.1

/-- Every convex-cocompact subgroup `Γ ≤ PSL(2, ℝ)` acts cocompactly on `convexHullLimitSet Γ`. -/
theorem IsConvexCocompact.exists_compact_cover_convexHullLimitSet {Γ : Subgroup PSL(2, ℝ)}
    (hΓ : IsConvexCocompact Γ) :
    ∃ K : Set ℍ, IsCompact K ∧ convexHullLimitSet Γ ⊆ ⋃ γ : Γ, γ • K := by
  obtain ⟨_, C, hC_ne, hC_cl, hC_conv, hC_inv, K, hK, hcov⟩ := hΓ
  exact ⟨K, hK, (convexHullLimitSet_subset_of_isClosed_isGeodesicallyConvex
    hC_ne hC_cl hC_conv hC_inv).trans hcov⟩

/-- A discrete subgroup with nonempty `convexHullLimitSet Γ` covered by `Γ`-translates of a
compact set is convex-cocompact. -/
theorem isConvexCocompact_of_nonempty_convexHullLimitSet {Γ : Subgroup PSL(2, ℝ)}
    [DiscreteTopology Γ] (hne : (convexHullLimitSet Γ).Nonempty)
    (hcov : ∃ K : Set ℍ, IsCompact K ∧ convexHullLimitSet Γ ⊆ ⋃ γ : Γ, γ • K) :
    IsConvexCocompact Γ :=
  ⟨inferInstance, convexHullLimitSet Γ, hne, isClosed_convexHullLimitSet Γ,
    isGeodesicallyConvex_convexHullLimitSet Γ, fun _ hγ ↦ smul_convexHullLimitSet_eq hγ, hcov⟩

private lemma false_of_upperRightHom_mem_of_cocompact {Γ' : Subgroup PSL(2, ℝ)}
    [DiscreteTopology Γ'] {w : ℝ} (hw : w ≠ 0) (hw_mem : upperRightHom w ∈ Γ')
    {C' K' : Set ℍ} (hC'_ne : C'.Nonempty) (hC'_conv : Metric.IsGeodesicallyConvex C')
    (hC'_inv : ∀ γ ∈ Γ', γ • C' = C') (hK'_comp : IsCompact K')
    (hK'_cov : C' ⊆ ⋃ γ : Γ', γ • K') : False := by
  obtain ⟨z₀, hz₀⟩ := hC'_ne
  let z : ℕ → ℍ := fun n ↦ upperRightHom ((n : ℝ) * w) • z₀
  have hz_mem : ∀ n : ℕ, z n ∈ C' := fun n ↦ by
    have hp : upperRightHom ((n : ℝ) * w) = upperRightHom w ^ n := by
      rw [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
    dsimp only [z]; rw [hp, ← hC'_inv _ (Γ'.pow_mem hw_mem n)]; exact Set.smul_mem_smul_set hz₀
  let m : ℕ → ℍ := fun n ↦ geodesicLine (geodesicBetween z₀ (z n)) (dist z₀ (z n) / 2)
  have hm_mem : ∀ n : ℕ, m n ∈ C' := fun n ↦
    geodesicSegment_subset_of_isGeodesicallyConvex hC'_conv hz₀ (hz_mem n)
      ((mem_geodesicSegment_iff _ _ _).mpr ⟨dist z₀ (z n) / 2,
        ⟨div_nonneg dist_nonneg zero_le_two, half_le_self dist_nonneg⟩, rfl⟩)
  have hm_im : ∀ n : ℕ, 1 ≤ n → (n : ℝ) * |w| / 2 ≤ (m n).im := fun n hn ↦ by
    have hz_re : (z n).re = z₀.re + (n : ℝ) * w := by
      dsimp only [z]; rw [TauCeti.UpperHalfPlane.upperRightHom_smul, UpperHalfPlane.vadd_re]; ring
    have hz_im : (z n).im = z₀.im := by
      dsimp only [z]; rw [TauCeti.UpperHalfPlane.upperRightHom_smul, UpperHalfPlane.vadd_im]
    have hd0 : dist z₀ (m n) = dist z₀ (z n) / 2 := by
      conv_lhs => rw [← geodesicLine_geodesicBetween_zero z₀ (z n)]
      dsimp only [m]; rw [dist_geodesicLine, zero_sub, abs_neg,
        abs_of_nonneg (div_nonneg dist_nonneg zero_le_two)]
    have hdn : dist (z n) (m n) = dist z₀ (z n) / 2 := by
      conv_lhs => rw [← geodesicLine_geodesicBetween_dist z₀ (z n)]
      dsimp only [m]; rw [dist_geodesicLine,
        show dist z₀ (z n) - dist z₀ (z n) / 2 = dist z₀ (z n) / 2 by ring,
        abs_of_nonneg (div_nonneg dist_nonneg zero_le_two)]
    have hm_re : (m n).re = z₀.re + (n : ℝ) * w / 2 := by
      have hc : Real.cosh (dist z₀ (m n)) = Real.cosh (dist (z n) (m n)) := by rw [hd0, hdn]
      rw [UpperHalfPlane.cosh_dist', UpperHalfPlane.cosh_dist', hz_re, hz_im] at hc
      field_simp [z₀.im_pos.ne', (m n).im_pos.ne'] at hc
      have hmul : (n : ℝ) * w * (2 * (m n).re - 2 * z₀.re - (n : ℝ) * w) = 0 := by linarith
      linarith [(mul_eq_zero.mp hmul).resolve_left
        (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hw)]
    let Kval : ℝ := z₀.im ^ 2 + ((n : ℝ) * w) ^ 2 / 4
    have hL : Real.cosh (dist z₀ (z n)) + 1 = 2 * Kval / z₀.im ^ 2 := by
      rw [UpperHalfPlane.cosh_dist', hz_re,
        hz_im]; dsimp only [Kval]; field_simp [z₀.im_pos.ne']; ring
    have hR : Real.cosh (dist z₀ (m n)) = ((m n).im ^ 2 + Kval) / (2 * z₀.im * (m n).im) := by
      rw [UpperHalfPlane.cosh_dist', hm_re]; dsimp only [Kval]
      field_simp [z₀.im_pos.ne', (m n).im_pos.ne']; ring
    have h2 : Real.cosh (dist z₀ (z n)) + 1 = 2 * Real.cosh (dist z₀ (m n)) ^ 2 := by
      have h2d : 2 * dist z₀ (m n) = dist z₀ (z n) := by linarith
      have := Real.cosh_two_mul (dist z₀ (m n)); have := Real.cosh_sq (dist z₀ (m n))
      rw [h2d] at *; linarith
    rw [hL, hR, div_pow, mul_div_assoc', show (2 * z₀.im * (m n).im) ^ 2 =
        2 * (z₀.im ^ 2) * (2 * (m n).im ^ 2) by ring] at h2
    have hmul : 2 * Kval * (2 * (m n).im ^ 2) = ((m n).im ^ 2 + Kval) ^ 2 := by
      have hd1 : z₀.im ^ 2 ≠ 0 := pow_ne_zero 2 z₀.im_pos.ne'
      rw [div_eq_div_iff hd1 (by positivity [(m n).im_pos])] at h2
      exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hd1) (by linear_combination h2)
    have hm_sq : (m n).im ^ 2 = Kval :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp (by linear_combination -hmul))
    dsimp only [Kval] at hm_sq
    have hsq : ((n : ℝ) * |w| / 2) ^ 2 ≤ (m n).im ^ 2 := by
      rw [hm_sq, div_pow, mul_pow, sq_abs]; nlinarith [sq_nonneg z₀.im]
    exact (abs_le_of_sq_le_sq' hsq (m n).im_pos.le).2
  have hdisp : Tendsto (fun n : ℕ ↦ dist (upperRightHom w • m n) (m n)) atTop (𝓝 0) := by
    have hle : ∀ n : ℕ, 1 ≤ n → dist (upperRightHom w • m n) (m n) ≤ 4 / (n : ℝ) := fun n hn ↦ by
      have hd_nn : 0 ≤ dist (upperRightHom w • m n) (m n) := dist_nonneg
      have hcosh : Real.cosh (dist (upperRightHom w • m n) (m n)) =
          1 + w ^ 2 / (2 * (m n).im ^ 2) := by
        rw [UpperHalfPlane.cosh_dist', TauCeti.UpperHalfPlane.upperRightHom_smul,
          UpperHalfPlane.vadd_re, UpperHalfPlane.vadd_im]; field_simp [(m n).im_pos.ne']; ring
      have h2sinh : 2 * Real.sinh (dist (upperRightHom w • m n) (m n) / 2) ^ 2 =
          w ^ 2 / (2 * (m n).im ^ 2) := by
        have := Real.cosh_two_mul (dist (upperRightHom w • m n) (m n) / 2)
        have := Real.cosh_sq (dist (upperRightHom w • m n) (m n) / 2)
        rw [mul_div_cancel₀ _ two_ne_zero] at *; linarith
      have hsinh_ge : dist (upperRightHom w • m n) (m n) / 4 ≤
          Real.sinh (dist (upperRightHom w • m n) (m n) / 2) := by
        have := Real.add_one_le_exp (dist (upperRightHom w • m n) (m n) / 2)
        have := Real.exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg hd_nn zero_le_two))
        rw [Real.sinh_eq]; linarith
      have hden_ge : ((n : ℝ) * |w| / 2) ^ 2 ≤ (m n).im ^ 2 :=
        pow_le_pow_left₀ (by positivity : 0 ≤ (n : ℝ) * |w| / 2) (hm_im n hn) 2
      have hbd : w ^ 2 / (2 * (m n).im ^ 2) ≤ 2 * (1 / (n : ℝ)) ^ 2 :=
        (div_le_div_of_nonneg_left (sq_nonneg w) (by positivity : 0 < 2 * ((n : ℝ) * |w| / 2) ^ 2)
          (by linarith)).trans_eq
            (by rw [div_pow, mul_pow, sq_abs]; field_simp [hw, (Nat.cast_pos.mpr hn).ne'])
      have hsq : (dist (upperRightHom w • m n) (m n) / 4) ^ 2 ≤ (1 / (n : ℝ)) ^ 2 := by
        have := pow_le_pow_left₀ (div_nonneg hd_nn (by norm_num)) hsinh_ge 2; linarith
      have hd4 := (abs_le_of_sq_le_sq' hsq (by positivity)).2
      linarith [show 4 * (1 / (n : ℝ)) = 4 / (n : ℝ) by ring]
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) (eventually_atTop.mpr ⟨1, hle⟩)
      (by simpa [div_eq_mul_inv] using (tendsto_const_nhds (x :=
        (4 : ℝ))).mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
  choose γ x hxK hx_eq using fun n : ℕ ↦ Set.mem_iUnion.mp (hK'_cov (hm_mem n))
  obtain ⟨w₀, _, φ, hφ, hw₀⟩ := hK'_comp.tendsto_subseq hxK
  let h : ℕ → Γ' := fun k ↦ (γ (φ k))⁻¹ * ⟨upperRightHom w, hw_mem⟩ * γ (φ k)
  have hh_tend : Tendsto (fun k ↦ dist ((h k : PSL(2, ℝ)) • w₀) w₀) atTop (𝓝 0) := by
    have hbound : Tendsto (fun k ↦ 2 * dist (x (φ k)) w₀ +
        dist (upperRightHom w • m (φ k)) (m (φ k))) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, dist_self, mul_zero, zero_add] using
        ((hw₀.dist (tendsto_const_nhds (x := w₀))).const_mul 2).add (hdisp.comp hφ.tendsto_atTop)
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_) hbound
    have ht := dist_triangle4 ((h k : PSL(2, ℝ)) • w₀) ((h k : PSL(2, ℝ)) • x (φ k)) (x (φ k)) w₀
    have h1 : dist ((h k : PSL(2, ℝ)) • w₀) ((h k : PSL(2, ℝ)) • x (φ k)) = dist (x (φ k)) w₀ := by
      rw [dist_smul, dist_comm]
    have hγx : (γ (φ k) : PSL(2, ℝ)) • x (φ k) = m (φ k) := hx_eq (φ k)
    have h2 : dist ((h k : PSL(2, ℝ)) • x (φ k)) (x (φ k)) =
        dist (upperRightHom w • m (φ k)) (m (φ k)) := by
      have hact : ((h k : PSL(2, ℝ)) • x (φ k)) =
          (γ (φ k) : PSL(2, ℝ))⁻¹ • (upperRightHom w • m (φ k)) := by
        dsimp only [h]
        change ((γ (φ k) : PSL(2, ℝ))⁻¹ * upperRightHom w * (γ (φ k) : PSL(2, ℝ))) • x (φ k) = _
        rw [mul_smul, mul_smul, hγx]
      rw [hact, show x (φ k) = (γ (φ k) : PSL(2, ℝ))⁻¹ • m (φ k) by rw [← hγx, inv_smul_smul],
        dist_smul]
    linarith
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hh_tend (Iio_mem_nhds zero_lt_one))
  have hfin :
      ({k : Γ' | ((k : Γ') • Metric.closedBall w₀ 1 ∩ Metric.closedBall w₀ 1).Nonempty}).Finite :=
    ProperlyDiscontinuousSMul.finite_disjoint_inter_image (isCompact_closedBall w₀ 1)
      (isCompact_closedBall w₀ 1)
  obtain ⟨k₀, hk₀_inf⟩ : ∃ k₀ : Γ', Set.Infinite {k : ℕ | N₀ ≤ k ∧ h k = k₀} := by
    by_contra hall; push Not at hall
    exact (Set.Ici_infinite N₀) ((hfin.biUnion fun k₀ _ ↦ hall k₀).subset fun k hk ↦
      Set.mem_biUnion ⟨(h k : PSL(2, ℝ)) • w₀, ⟨w₀, Metric.mem_closedBall_self zero_le_one, rfl⟩,
        Metric.mem_closedBall.mpr (hN₀ k hk).le⟩ ⟨hk, rfl⟩)
  have hk₀_fix : (k₀ : PSL(2, ℝ)) • w₀ = w₀ := dist_eq_zero.mp <| le_antisymm
    (le_of_forall_pos_le_add fun ε hε ↦ by
      obtain ⟨M, hM⟩ := eventually_atTop.mp (hh_tend (Iio_mem_nhds hε))
      obtain ⟨k, ⟨_, hhk⟩, hMk⟩ := hk₀_inf.exists_gt M
      rw [zero_add, ← hhk]; exact (hM k hMk.le).le) dist_nonneg
  obtain ⟨k, _, hhk⟩ := hk₀_inf.nonempty
  have hfix : upperRightHom w • ((γ (φ k) : PSL(2, ℝ)) • w₀) = (γ (φ k) : PSL(2, ℝ)) • w₀ := by
    have : (h k : PSL(2, ℝ)) • w₀ = w₀ := hhk ▸ hk₀_fix
    dsimp only [h] at this
    change ((γ (φ k) : PSL(2, ℝ))⁻¹ * upperRightHom w * (γ (φ k) : PSL(2, ℝ))) • w₀ = w₀ at this
    rwa [mul_smul, mul_smul, inv_smul_eq_iff] at this
  have hre := congrArg UpperHalfPlane.re hfix
  rw [TauCeti.UpperHalfPlane.upperRightHom_smul, UpperHalfPlane.vadd_re] at hre
  exact hw (by linarith)

/-- Conjugation invariance of `PaperLib.Fuchsian.IsConvexCocompact`. -/
theorem isConvexCocompact_conj_iff (g : PSL(2, ℝ)) (Γ : Subgroup PSL(2, ℝ)) :
    IsConvexCocompact (ConjAct.toConjAct g • Γ) ↔ IsConvexCocompact Γ := by
  have hconj : ∀ (a : PSL(2, ℝ)) (H : Subgroup PSL(2, ℝ)),
      IsConvexCocompact H → IsConvexCocompact (ConjAct.toConjAct a • H) := by
    intro a H ⟨_, C, hC_ne, hC_cl, hC_conv, hC_inv, K, hK, hcov⟩
    refine ⟨TauCeti.discreteTopology_of_conjAct_smul_eq rfl, a • C, hC_ne.smul_set,
      (isometry_smul ℍ a).isClosedEmbedding.isClosed_iff_image_isClosed.mp hC_cl,
      show Metric.IsGeodesicallyConvex (a • C) from
        Metric.isGeodesicallyConvex_isometryEquiv_image ⟨MulAction.toPerm a, isometry_smul ℍ a⟩
          hC_conv, fun γ hγ ↦ ?_, a • K, hK.smul a, ?_⟩
    · rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv,
        ConjAct.toConjAct_smul, inv_inv] at hγ
      rw [smul_smul, show γ * a = a * (a⁻¹ * γ * a) by group, ← smul_smul, hC_inv _ hγ]
    · rintro z ⟨c, hc, rfl⟩
      obtain ⟨⟨γ, hγ⟩, k, hk, heq⟩ := Set.mem_iUnion.mp (hcov hc)
      dsimp only at heq; rw [Subgroup.smul_def] at heq
      have haγ : a * γ * a⁻¹ ∈ ConjAct.toConjAct a • H := by
        rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv,
          ConjAct.toConjAct_smul, inv_inv]; simpa [mul_assoc] using hγ
      exact Set.mem_iUnion.mpr ⟨⟨a * γ * a⁻¹, haγ⟩, a • k, Set.smul_mem_smul_set hk,
        by change (a * γ * a⁻¹) • (a • k) = a • c; rw [mul_smul, mul_smul, inv_smul_smul, heq]⟩
  exact ⟨fun h ↦ by simpa [smul_smul, ← map_mul] using hconj g⁻¹ _ h, hconj g Γ⟩

/-- Every convex-cocompact subgroup of `PSL(2, ℝ)` contains no parabolic elements. -/
theorem IsConvexCocompact.not_isParabolic {Γ : Subgroup PSL(2, ℝ)} (hΓ : IsConvexCocompact Γ)
    {γ : PSL(2, ℝ)} (hγ : γ ∈ Γ) : ¬ Matrix.ProjectiveSpecialLinearGroup.IsParabolic γ := by
  intro hpar
  obtain ⟨σ, w, hw, hconj⟩ :=
    Matrix.ProjectiveSpecialLinearGroup.isParabolic_iff_exists_conj_upperRightHom.mp hpar
  obtain ⟨_, C', hC'_ne, _, hC'_conv, hC'_inv, K', hK'_comp, hK'_cov⟩ :=
    (isConvexCocompact_conj_iff σ⁻¹ Γ).mpr hΓ
  have hw_mem : upperRightHom w ∈ (ConjAct.toConjAct σ⁻¹ • Γ : Subgroup PSL(2, ℝ)) := by
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv,
      ConjAct.toConjAct_smul, inv_inv]; simpa [hconj, mul_assoc] using hγ
  exact false_of_upperRightHom_mem_of_cocompact hw hw_mem hC'_ne hC'_conv hC'_inv hK'_comp hK'_cov

/-- **Negative witness**: the discrete elementary parabolic group `⟨z ↦ z + 1⟩` is not
convex-cocompact. -/
theorem not_isConvexCocompact_zpowers_upperRightHom :
    ¬ IsConvexCocompact (Subgroup.zpowers (upperRightHom (1 : ℝ))) :=
  fun hcc ↦ hcc.not_isParabolic (Subgroup.mem_zpowers _)
    (Matrix.ProjectiveSpecialLinearGroup.isParabolic_upperRightHom_iff.mpr one_ne_zero)

/-- **Positive witness**: the trivial subgroup `⊥ ≤ PSL(2, ℝ)` is convex-cocompact. -/
theorem isConvexCocompact_bot : IsConvexCocompact (⊥ : Subgroup PSL(2, ℝ)) :=
  ⟨inferInstance, {UpperHalfPlane.I}, Set.singleton_nonempty _, isClosed_singleton,
    Metric.isGeodesicallyConvex_iff.mpr fun _ a b hγ ha hb _ ht ↦ by
      rw [Set.mem_singleton_iff] at ha hb ⊢; rw [ha, hb] at hγ
      exact (dist_eq_zero.mp
          (by simpa [hγ.source] using hγ.dist_eq 0 ⟨le_rfl, zero_le_one⟩ _ ht)).symm,
    fun γ hγ ↦ by simp [Subgroup.mem_bot.mp hγ],
    {UpperHalfPlane.I}, isCompact_singleton, fun z hz ↦ Set.mem_iUnion.mpr ⟨1, by simpa using hz⟩⟩

end PaperLib.Fuchsian
