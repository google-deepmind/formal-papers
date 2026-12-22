module

public import PaperLib.Geometry.Convex.Epigraph.Inradius
public import PaperLib.Geometry.Convex.JohnUniqueness
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Analysis.BoundedVariation.Perimeter

import PaperLib.Geometry.Convex.HausdorffSymmDiff
import PaperLib.Geometry.Convex.HausdorffVolume
import PaperLib.Geometry.Convex.NonSymmetricJohn
import PaperLib.Geometry.Convex.SupportFunction
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.HausdorffDimension
import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.Analysis.BoundedVariation.Convex
import TauCeti.Analysis.BoundedVariation.ParallelVolume

/-!
# Axis-Aligned Ellipsoids, Inradius–Perimeter Inequality, and Slab Width Bounds

This module develops Euclidean ellipsoid geometry, homothetic Hausdorff sandwiching, the sharp
inradius–perimeter volume inequality, Steinhagen-type slab width bounds, and the planar
inradius–diameter triangle area inequality:

- **Axis-aligned ellipsoids** (`Convex.openEllipsoid`, `Convex.closedEllipsoid`) on
  `EuclideanSpace ℝ (Fin d)`: openness, compactness, convexity, closure/interior duality,
  positive scaling, Lebesgue volume, diameter, and inradius.
- **Spectral ellipsoid factorization and John ellipsoids**: diagonalization of arbitrary affine
  images of `Metric.ball 0 1` into `g '' openEllipsoid a` via an affine isometry equivalence `g`
  and antitone semi-axes `a` (`Convex.exists_affineIsometryEquiv_eq_openEllipsoid`), together with
  inscribed/circumscribed John ellipsoid sandwiching
  (`Convex.exists_affineIsometryEquiv_john_ellipsoid`,
  `Convex.exists_affineIsometryEquiv_maximal_john_ellipsoid`) and the open-convex identity
  `interior (closure Ω) = Ω` (`Convex.interior_closure_eq_of_isOpen_convex`).
- **Homothetic Hausdorff sandwiching**
  (`Convex.exists_homothetic_sandwich_of_tendsto_hausdorffDist`): for a compact convex set `K`
  containing `Metric.closedBall 0 r₀`, Hausdorff convergence of nonempty compact convex sets
  `Kseq n → K` yields eventual `(1 - ε) • K ⊆ Kseq n ⊆ (1 + ε) • K`.
- **Inradius–perimeter and diameter bounds** (`Convex.volume_real_le_inradius_mul_perimeter`,
  `Convex.volume_real_le_inradius_mul_diam_rpow`): for every nonempty open bounded convex set `Ω`
  in `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`),
  `volume.real Ω ≤ inradius Ω * (TauCeti.perimeter volume ⊤ Ω).toReal`, proved via an `ε`-net
  outer convex polytope `Q_ε`, slice-to-facet translation isometries, and convex perimeter
  monotonicity.
- **Slab width and 2D area** (`Convex.exists_slab_width_le_finrank_succ_mul_inradius`,
  `Convex.inradius_mul_diam_div_two_le_volume_real_finTwo`): every nonempty open bounded convex
  set in `EuclideanSpace ℝ (Fin d)` lies in a slab of width `(d + 1) * inradius Ω`, and every
  planar one satisfies `inradius Ω * Metric.diam Ω / 2 ≤ volume.real Ω`.

## Main declarations

- `Convex.openEllipsoid`, `Convex.closedEllipsoid`, `Convex.openEllipsoid_def`,
  `Convex.closedEllipsoid_def`, `Convex.mem_openEllipsoid`, `Convex.mem_closedEllipsoid`
- `Convex.isOpen_openEllipsoid`, `Convex.isCompact_closedEllipsoid`,
  `Convex.convex_openEllipsoid`, `Convex.convex_closedEllipsoid`,
  `Convex.closure_openEllipsoid`, `Convex.interior_closedEllipsoid`,
  `Convex.nonempty_openEllipsoid`, `Convex.openEllipsoid_smul`
- `Convex.volume_real_openEllipsoid`, `Convex.volume_real_closedEllipsoid`,
  `Convex.diam_openEllipsoid`, `Convex.inradius_openEllipsoid`
- `Convex.interior_closure_eq_of_isOpen_convex`,
  `Convex.exists_affineIsometryEquiv_eq_openEllipsoid`,
  `Convex.exists_affineIsometryEquiv_maximal_john_ellipsoid`,
  `Convex.exists_affineIsometryEquiv_john_ellipsoid`
- `Convex.exists_homothetic_sandwich_of_tendsto_hausdorffDist`
- `Convex.volume_real_le_inradius_mul_perimeter`,
  `Convex.volume_real_le_inradius_mul_diam_rpow`
- `Convex.exists_slab_width_le_finrank_succ_mul_inradius`,
  `Convex.inradius_mul_diam_div_two_le_volume_real_finTwo`

## References

* Michiel van den Berg, Andrea Malchiodi, *On some variational problems involving capacity,
  torsional rigidity, perimeter and measure*, arXiv:2109.04915 (2021) (source licensed under CC
  BY 4.0).
-/

public section

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal InnerProductSpace Matrix NNReal Pointwise RealInnerProductSpace

namespace Convex

/-! ### 1. Axis-Aligned Ellipsoids -/

section AxisEllipsoids

/-- The open axis-aligned ellipsoid in `EuclideanSpace ℝ (Fin d)` with semi-axes `a : Fin d → ℝ`,
defined as `{x | ∑ i, (x i / a i) ^ 2 < 1}`. -/
@[expose] def openEllipsoid {d : ℕ} (a : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∑ i, (x i / a i) ^ 2 < 1}

/-- The closed axis-aligned ellipsoid in `EuclideanSpace ℝ (Fin d)` with semi-axes
`a : Fin d → ℝ`, defined as `{x | ∑ i, (x i / a i) ^ 2 ≤ 1}`. -/
@[expose] def closedEllipsoid {d : ℕ} (a : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∑ i, (x i / a i) ^ 2 ≤ 1}

theorem openEllipsoid_def {d : ℕ} (a : Fin d → ℝ) :
    openEllipsoid a = {x | ∑ i, (x i / a i) ^ 2 < 1} := rfl

theorem closedEllipsoid_def {d : ℕ} (a : Fin d → ℝ) :
    closedEllipsoid a = {x | ∑ i, (x i / a i) ^ 2 ≤ 1} := rfl

@[simp, grind =]
theorem mem_openEllipsoid {d : ℕ} {a : Fin d → ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ openEllipsoid a ↔ ∑ i, (x i / a i) ^ 2 < 1 := Iff.rfl

@[simp, grind =]
theorem mem_closedEllipsoid {d : ℕ} {a : Fin d → ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ closedEllipsoid a ↔ ∑ i, (x i / a i) ^ 2 ≤ 1 := Iff.rfl

private lemma mem_ball_zero_one_iff_sum_sq {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 ↔ ∑ i, y i ^ 2 < 1 := by
  rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [Real.sqrt_lt' one_pos, one_pow]

private lemma mem_closedBall_zero_one_iff_sum_sq {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ↔ ∑ i, y i ^ 2 ≤ 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs]; rw [Real.sqrt_le_one]

private noncomputable def diagInvLinear {d : ℕ} (a : Fin d → ℝ) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := WithLp.toLp 2 (fun i ↦ x i / a i)
  map_add' x y := by ext i; simp [add_div]
  map_smul' c x := by ext i; simp [mul_div_assoc]

private lemma diagInvLinear_apply {d : ℕ} (a : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    diagInvLinear a x i = x i / a i := rfl

private noncomputable def diagLinearEquiv {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) :
    EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := WithLp.toLp 2 (fun i ↦ a i * x i)
  invFun x := WithLp.toLp 2 (fun i ↦ x i / a i)
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp [mul_left_comm]
  left_inv x := by ext i; simp [(ha i).ne']
  right_inv x := by ext i; exact mul_div_cancel₀ _ (ha i).ne'

private lemma diagLinearEquiv_apply {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, 0 < a i)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    diagLinearEquiv ha x i = a i * x i := rfl

private lemma diagLinearEquiv_symm_apply {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, 0 < a i)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (diagLinearEquiv ha).symm x i = x i / a i := rfl

private lemma openEllipsoid_eq_image_ball {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) :
    openEllipsoid a = diagLinearEquiv ha '' Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  ext x; rw [mem_openEllipsoid]
  refine ⟨fun hx ↦ ⟨(diagLinearEquiv ha).symm x, ?_, (diagLinearEquiv ha).apply_symm_apply x⟩,
    ?_⟩
  · rw [mem_ball_zero_one_iff_sum_sq]; simpa [diagLinearEquiv_symm_apply] using hx
  · rintro ⟨y, hy, rfl⟩; rw [mem_ball_zero_one_iff_sum_sq] at hy
    simpa [diagLinearEquiv_apply, (ha _).ne'] using hy

private lemma closedEllipsoid_eq_image_closedBall {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) :
    closedEllipsoid a =
      diagLinearEquiv ha '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  ext x; rw [mem_closedEllipsoid]
  refine ⟨fun hx ↦ ⟨(diagLinearEquiv ha).symm x, ?_, (diagLinearEquiv ha).apply_symm_apply x⟩,
    ?_⟩
  · rw [mem_closedBall_zero_one_iff_sum_sq]; simpa [diagLinearEquiv_symm_apply] using hx
  · rintro ⟨y, hy, rfl⟩; rw [mem_closedBall_zero_one_iff_sum_sq] at hy
    simpa [diagLinearEquiv_apply, (ha _).ne'] using hy

private lemma openEllipsoid_eq_preimage {d : ℕ} (a : Fin d → ℝ) :
    openEllipsoid a = diagInvLinear a ⁻¹' Metric.ball 0 1 := by
  ext x; rw [mem_openEllipsoid, Set.mem_preimage, mem_ball_zero_one_iff_sum_sq]
  simp only [diagInvLinear_apply]

private lemma closedEllipsoid_eq_preimage {d : ℕ} (a : Fin d → ℝ) :
    closedEllipsoid a = diagInvLinear a ⁻¹' Metric.closedBall 0 1 := by
  ext x; rw [mem_closedEllipsoid, Set.mem_preimage, mem_closedBall_zero_one_iff_sum_sq]
  simp only [diagInvLinear_apply]

/-- An axis-aligned open ellipsoid is open. -/
theorem isOpen_openEllipsoid {d : ℕ} (a : Fin d → ℝ) : IsOpen (openEllipsoid a) := by
  rw [openEllipsoid_eq_preimage]
  exact Metric.isOpen_ball.preimage (diagInvLinear a).continuous_of_finiteDimensional

/-- An axis-aligned closed ellipsoid with strictly positive semi-axes is compact. -/
theorem isCompact_closedEllipsoid {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) :
    IsCompact (closedEllipsoid a) := by
  rw [closedEllipsoid_eq_image_closedBall ha]
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).image
    (diagLinearEquiv ha).toLinearMap.continuous_of_finiteDimensional

/-- An axis-aligned open ellipsoid is convex. -/
theorem convex_openEllipsoid {d : ℕ} (a : Fin d → ℝ) : Convex ℝ (openEllipsoid a) := by
  rw [openEllipsoid_eq_preimage]
  exact (convex_ball (0 : EuclideanSpace ℝ (Fin d)) 1).linear_preimage (diagInvLinear a)

/-- An axis-aligned closed ellipsoid is convex. -/
theorem convex_closedEllipsoid {d : ℕ} (a : Fin d → ℝ) : Convex ℝ (closedEllipsoid a) := by
  rw [closedEllipsoid_eq_preimage]
  exact (convex_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).linear_preimage (diagInvLinear a)

/-- The closure of an open axis-aligned ellipsoid with positive semi-axes is the corresponding
closed ellipsoid. -/
theorem closure_openEllipsoid {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) :
    closure (openEllipsoid a) = closedEllipsoid a := by
  let h : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
    (diagLinearEquiv ha).toContinuousLinearEquiv.toHomeomorph
  rw [openEllipsoid_eq_image_ball ha, closedEllipsoid_eq_image_closedBall ha]
  change closure (h '' Metric.ball 0 1) = h '' Metric.closedBall 0 1
  rw [← h.image_closure, closure_ball (0 : EuclideanSpace ℝ (Fin d)) one_ne_zero]

/-- The interior of a closed axis-aligned ellipsoid with positive semi-axes is the corresponding
open ellipsoid. -/
theorem interior_closedEllipsoid {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) :
    interior (closedEllipsoid a) = openEllipsoid a := by
  let h : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
    (diagLinearEquiv ha).toContinuousLinearEquiv.toHomeomorph
  rw [closedEllipsoid_eq_image_closedBall ha, openEllipsoid_eq_image_ball ha]
  change interior (h '' Metric.closedBall 0 1) = h '' Metric.ball 0 1
  rw [← h.image_interior, interior_closedBall (0 : EuclideanSpace ℝ (Fin d)) one_ne_zero]

/-- Every open axis-aligned ellipsoid contains `0` and is therefore nonempty. -/
theorem nonempty_openEllipsoid {d : ℕ} (a : Fin d → ℝ) : (openEllipsoid a).Nonempty :=
  ⟨0, by simp [mem_openEllipsoid]⟩

private lemma ellipsoid_sum_smul {d : ℕ} (a : Fin d → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, ((c⁻¹ • x) i / a i) ^ 2 = ∑ i : Fin d, (x i / (c * a i)) ^ 2 := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [PiLp.smul_apply, smul_eq_mul]; rw [inv_mul_eq_div, div_div]

/-- Positive scalar multiplication of the semi-axes scales an open axis-aligned ellipsoid
homothetically. -/
theorem openEllipsoid_smul {d : ℕ} {a : Fin d → ℝ} {c : ℝ} (hc : 0 < c) :
    openEllipsoid (c • a) = c • openEllipsoid a := by
  ext x
  simp only [mem_openEllipsoid, Pi.smul_apply, smul_eq_mul, Set.mem_smul_set_iff_inv_smul_mem₀
    hc.ne', ellipsoid_sum_smul a c]

private lemma closedEllipsoid_smul {d : ℕ} {a : Fin d → ℝ} {c : ℝ} (hc : 0 < c) :
    closedEllipsoid (c • a) = c • closedEllipsoid a := by
  ext x
  simp only [mem_closedEllipsoid, Pi.smul_apply, smul_eq_mul, Set.mem_smul_set_iff_inv_smul_mem₀
    hc.ne', ellipsoid_sum_smul a c]

private lemma det_diagLinearEquiv {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) :
    LinearMap.det (diagLinearEquiv ha : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      ∏ i, a i := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  have hmat :
      LinearMap.toMatrix b b
          (diagLinearEquiv ha : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
        Matrix.diagonal a := by
    ext i j
    simp only [b, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_repr, LinearEquiv.coe_toLinearMap,
      diagLinearEquiv_apply, EuclideanSpace.basisFun_apply, PiLp.single_apply,
      Matrix.diagonal_apply]
    split_ifs <;> simp
  rw [hmat, Matrix.det_diagonal]

/-- The real Lebesgue volume of an open axis-aligned ellipsoid with positive semi-axes equals
`(∏ i, a i) * volume.real (Metric.ball 0 1)`. -/
theorem volume_real_openEllipsoid {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) :
    volume.real (openEllipsoid a) =
      (∏ i, a i) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  rw [openEllipsoid_eq_image_ball ha, measureReal_def]
  change (volume ((diagLinearEquiv ha :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) '' Metric.ball 0 1)).toReal = _
  rw [Measure.addHaar_image_linearMap volume _ _, det_diagLinearEquiv ha,
    abs_of_pos (Finset.prod_pos fun i _ ↦ ha i), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ ↦ (ha i).le), ← measureReal_def]

private lemma volume_closedBall_eq_volume_ball {d : ℕ} :
    volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) =
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  rcases subsingleton_or_nontrivial (EuclideanSpace ℝ (Fin d)) with _ | _
  · congr 1; ext x; simp [Subsingleton.elim x 0]
  · exact Measure.addHaar_closedBall_eq_addHaar_ball volume 0 1

/-- The real Lebesgue volume of a closed axis-aligned ellipsoid with positive semi-axes equals
`(∏ i, a i) * volume.real (Metric.ball 0 1)`. -/
theorem volume_real_closedEllipsoid {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) :
    volume.real (closedEllipsoid a) =
      (∏ i, a i) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  rw [closedEllipsoid_eq_image_closedBall ha, measureReal_def]
  change (volume ((diagLinearEquiv ha :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ''
        Metric.closedBall 0 1)).toReal = _
  rw [Measure.addHaar_image_linearMap volume _ _, det_diagLinearEquiv ha,
    abs_of_pos (Finset.prod_pos fun i _ ↦ ha i), volume_closedBall_eq_volume_ball,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ ↦ (ha i).le),
    ← measureReal_def]

private lemma smul_single_mem_openEllipsoid {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, 0 < a i)
    (i₀ : Fin d) {s : ℝ} (hs : |s| < a i₀) :
    s • EuclideanSpace.single i₀ (1 : ℝ) ∈ openEllipsoid a := by
  rw [mem_openEllipsoid]
  have hsum : ∑ i : Fin d, ((s • EuclideanSpace.single i₀ (1 : ℝ)) i / a i) ^ 2 =
      (s / a i₀) ^ 2 := by
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro i _ hij; simp [hij]
    · intro hi; exact False.elim (hi (Finset.mem_univ i₀))
  rw [hsum, div_pow, div_lt_one (sq_pos_of_pos (ha i₀)), ← sq_abs s]
  exact pow_lt_pow_left₀ hs (abs_nonneg s) (by norm_num)

/-- The metric diameter of an open axis-aligned ellipsoid with positive semi-axes equals twice
its largest semi-axis. -/
theorem diam_openEllipsoid {d : ℕ} [NeZero d] {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) :
    Metric.diam (openEllipsoid a) = 2 * Finset.univ.sup' Finset.univ_nonempty a := by
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty a
  have hM_le : ∀ i, a i ≤ M := fun i ↦ Finset.le_sup' a (Finset.mem_univ i)
  have hM_pos : 0 < M := lt_of_lt_of_le (ha ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩) (hM_le _)
  have hnorm_lt : ∀ x ∈ openEllipsoid a, ‖x‖ < M := fun x hx ↦ by
    rw [mem_openEllipsoid] at hx; rw [EuclideanSpace.norm_eq]
    have hterm (i : Fin d) : ‖x i‖ ^ 2 ≤ M ^ 2 * (x i / a i) ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs, div_pow]
      have hai : 0 < a i ^ 2 := sq_pos_of_pos (ha i)
      calc x i ^ 2 = a i ^ 2 * (x i ^ 2 / a i ^ 2) := (mul_div_cancel₀ _ hai.ne').symm
        _ ≤ M ^ 2 * (x i ^ 2 / a i ^ 2) := mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (ha i).le (hM_le i) 2) (div_nonneg (sq_nonneg _) hai.le)
    have hsq : ∑ i : Fin d, ‖x i‖ ^ 2 < M ^ 2 := by
      calc ∑ i : Fin d, ‖x i‖ ^ 2 ≤ ∑ i : Fin d, M ^ 2 * (x i / a i) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = M ^ 2 * ∑ i : Fin d, (x i / a i) ^ 2 := (Finset.mul_sum _ _ _).symm
        _ < M ^ 2 * 1 := mul_lt_mul_of_pos_left hx (sq_pos_of_pos hM_pos)
        _ = M ^ 2 := mul_one _
    exact (Real.sqrt_lt' hM_pos).mpr hsq
  refine le_antisymm (Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_) ?_
  · calc dist x y ≤ ‖x‖ + ‖y‖ := dist_le_norm_add_norm x y
      _ ≤ M + M := add_le_add (hnorm_lt x hx).le (hnorm_lt y hy).le
      _ = 2 * M := (two_mul M).symm
  · obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty a
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    by_cases hle : M ≤ ε / 2
    · linarith [Metric.diam_nonneg (s := openEllipsoid a)]
    · push Not at hle
      set t : ℝ := M - ε / 2
      have ht_pos : 0 < t := sub_pos.mpr hle
      have ht_lt : t < a i₀ := by rw [← hi₀]; exact sub_lt_self M (half_pos hε)
      let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
      have hbdd : Bornology.IsBounded (openEllipsoid a) :=
        (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin d))).mpr
          ⟨M, fun x hx ↦ mem_closedBall_zero_iff.mpr (hnorm_lt x hx).le⟩
      have hdist := Metric.dist_le_diam_of_mem hbdd
        (smul_single_mem_openEllipsoid ha i₀ (by rwa [abs_of_pos ht_pos]))
        (smul_single_mem_openEllipsoid ha i₀ (by rwa [abs_neg, abs_of_pos ht_pos]))
      have heq_dist : dist (t • e₀) ((-t) • e₀) = 2 * M - ε := by
        rw [dist_eq_norm, show t • e₀ - (-t) • e₀ = (2 * M - ε) • e₀ by
          simp only [t]; rw [neg_smul, sub_neg_eq_add, ← add_smul]; congr 1; ring,
          norm_smul, show ‖e₀‖ = 1 by simp [e₀], mul_one, Real.norm_of_nonneg (by linarith)]
      linarith

/-- The inradius of an open axis-aligned ellipsoid with positive semi-axes equals its smallest
semi-axis. -/
theorem inradius_openEllipsoid {d : ℕ} [NeZero d] {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) :
    inradius (openEllipsoid a) = Finset.univ.inf' Finset.univ_nonempty a := by
  set m : ℝ := Finset.univ.inf' Finset.univ_nonempty a
  have hm_le : ∀ i, m ≤ a i := fun i ↦ Finset.inf'_le a (Finset.mem_univ i)
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty a
  have hm_pos : 0 < m := by rw [show m = a i₀ from hi₀]; exact ha i₀
  have hbdd : Bornology.IsBounded (openEllipsoid a) :=
    (isCompact_closedEllipsoid ha).isBounded.subset fun _ hx ↦
      mem_closedEllipsoid.mpr (mem_openEllipsoid.mp hx).le
  have hBddAbove : BddAbove {r : ℝ | 0 < r ∧ ∃ x ∈ openEllipsoid a,
      Metric.ball x r ⊆ openEllipsoid a} :=
    ⟨Metric.diam (openEllipsoid a) / 2, fun _ ⟨_, _, _, hsub⟩ ↦ by
      linarith [two_mul_le_diam_of_ball_subset hbdd hsub]⟩
  have hball_m : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) m ⊆ openEllipsoid a := fun y hy ↦ by
    rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq] at hy
    rw [mem_openEllipsoid]
    have hy_sq : ∑ i : Fin d, y i ^ 2 < m ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using (Real.sqrt_lt' hm_pos).mp hy
    calc ∑ i : Fin d, (y i / a i) ^ 2
        ≤ ∑ i : Fin d, (y i / m) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [div_pow, div_pow]
          exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hm_pos)
            (pow_le_pow_left₀ hm_pos.le (hm_le i) 2)
      _ = (∑ i : Fin d, y i ^ 2) / m ^ 2 := by simp only [div_pow, ← Finset.sum_div]
      _ < m ^ 2 / m ^ 2 := div_lt_div_of_pos_right hy_sq (sq_pos_of_pos hm_pos)
      _ = 1 := div_self (sq_pos_of_pos hm_pos).ne'
  refine le_antisymm ?_ <| by
    rw [inradius_def]
    exact le_csSup hBddAbove ⟨hm_pos, 0, by simp [mem_openEllipsoid], hball_m⟩
  rw [inradius_def]
  refine csSup_le ⟨m, hm_pos, 0, by simp [mem_openEllipsoid], hball_m⟩ ?_
  rintro r ⟨hr, x, -, hsub⟩
  by_contra! hm_lt
  set t : ℝ := (m + r) / 2
  have ht_pos : 0 < t := by positivity
  have ht_lt : t < r := by dsimp [t]; linarith
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hplus : x + t • e₀ ∈ openEllipsoid a := hsub <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, he₀, mul_one,
      Real.norm_of_nonneg ht_pos.le]; exact ht_lt
  have hminus : x - t • e₀ ∈ openEllipsoid a := hsub <| by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, he₀, mul_one,
      Real.norm_of_nonneg ht_pos.le]; exact ht_lt
  have hneg_minus : -(x - t • e₀) ∈ openEllipsoid a := by
    rw [mem_openEllipsoid] at hminus ⊢
    refine lt_of_eq_of_lt (Finset.sum_congr rfl fun i _ ↦ ?_) hminus
    simp only [PiLp.neg_apply, PiLp.sub_apply, neg_div, div_pow, neg_sq]
  have hmid : (1 / 2 : ℝ) • (x + t • e₀) + (1 / 2 : ℝ) • (-(x - t • e₀)) ∈ openEllipsoid a :=
    convex_openEllipsoid a hplus hneg_minus (by norm_num) (by norm_num) (by norm_num)
  rw [show (1 / 2 : ℝ) • (x + t • e₀) + (1 / 2 : ℝ) • (-(x - t • e₀)) = t • e₀ by module,
    mem_openEllipsoid] at hmid
  have hsum : ∑ i : Fin d, ((t • e₀) i / a i) ^ 2 = (t / m) ^ 2 := by
    rw [Finset.sum_eq_single i₀]
    · rw [show m = a i₀ from hi₀]; simp [e₀]
    · intro i _ hij; simp [e₀, hij]
    · intro hi; exact False.elim (hi (Finset.mem_univ i₀))
  rw [hsum, div_pow, div_lt_one (sq_pos_of_pos hm_pos)] at hmid
  nlinarith [show t ^ 2 < m ^ 2 from hmid, show m < t by dsimp [t]; linarith]

end AxisEllipsoids

/-! ### 2. Closure-Interior Identity, Spectral Ellipsoid Factorization, and John Ellipsoid -/

section SpectralAndJohn

private lemma affineEquiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃ᵃ[ℝ] E) (x : E) : e x = e.linear x + e 0 := by
  have h := e.map_vadd 0 x
  simp only [vadd_eq_add, add_zero] at h
  rw [h, add_comm]

private noncomputable def affineEquivHomeomorph {d : ℕ}
    (e : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) where
  toEquiv := e.toEquiv
  continuous_toFun :=
    (e.linear.continuous_of_finiteDimensional.add continuous_const).congr fun x ↦
      (affineEquiv_apply e x).symm
  continuous_invFun :=
    (e.symm.linear.continuous_of_finiteDimensional.add continuous_const).congr fun x ↦
      (affineEquiv_apply e.symm x).symm

/-- For any open convex set `Ω` in a real normed space, `interior (closure Ω) = Ω`. -/
theorem interior_closure_eq_of_isOpen_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω) :
    interior (closure Ω) = Ω := by
  rcases Ω.eq_empty_or_nonempty with rfl | hne
  · simp
  · rw [hconv.interior_closure_eq_interior_of_nonempty_interior (by rwa [hopen.interior_eq]),
      hopen.interior_eq]

/-- **Spectral factorization of affine images of the unit ball**: for every affine equivalence `e`
on `EuclideanSpace ℝ (Fin d)`, there exist an affine isometry equivalence `g` and positive
antitone semi-axes `a : Fin d → ℝ` such that `e '' Metric.ball 0 1 = g '' openEllipsoid a`. -/
theorem exists_affineIsometryEquiv_eq_openEllipsoid {d : ℕ}
    (e : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)) :
    ∃ (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d)) (a : Fin d → ℝ),
      (∀ i, 0 < a i) ∧ Antitone a ∧
      e '' Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 = g '' openEllipsoid a := by
  let E := EuclideanSpace ℝ (Fin d)
  let B : E →ₗ[ℝ] E := (e.linear.symm : E →ₗ[ℝ] E)
  let Q : E →ₗ[ℝ] E := B.adjoint ∘ₗ B
  have hQ_symm : Q.IsSymmetric := fun x y ↦ by
    simp only [Q, LinearMap.coe_comp, Function.comp_apply]
    rw [B.adjoint_inner_left, ← B.adjoint_inner_right]
  have hQ_pos : ∀ x ≠ 0, 0 < ⟪x, Q x⟫_ℝ := fun x hx ↦ by
    simp only [Q, LinearMap.coe_comp, Function.comp_apply]
    rw [B.adjoint_inner_right, real_inner_self_eq_norm_sq]
    exact sq_pos_of_ne_zero (by simpa [B] using e.linear.symm.injective.ne hx)
  have hdim : Module.finrank ℝ E = d := finrank_euclideanSpace_fin
  let b' := hQ_symm.eigenvectorBasis hdim
  let μ := hQ_symm.eigenvalues hdim
  have hμ_pos : ∀ i, 0 < μ i := fun i ↦ by
    have hq := hQ_pos (b' i) (hQ_symm.hasEigenvector_eigenvectorBasis hdim i).2
    rwa [show Q (b' i) = μ i • b' i from hQ_symm.apply_eigenvectorBasis hdim i,
      inner_smul_right, real_inner_self_eq_norm_sq, b'.orthonormal.1 i, one_pow, mul_one] at hq
  let b : OrthonormalBasis (Fin d) ℝ E := b'.reindex Fin.revPerm.symm
  let a : Fin d → ℝ := fun i ↦ (√(μ (Fin.rev i)))⁻¹
  have ha_pos : ∀ i, 0 < a i := fun i ↦ inv_pos.mpr (Real.sqrt_pos.mpr (hμ_pos (Fin.rev i)))
  have ha_anti : Antitone a := fun i j hij ↦ inv_anti₀
    (Real.sqrt_pos.mpr (hμ_pos (Fin.rev i)))
    (Real.sqrt_le_sqrt (hQ_symm.eigenvalues_antitone hdim (Fin.rev_le_rev.mpr hij)))
  let U : E ≃ₗᵢ[ℝ] E := b.repr.symm
  let g : E ≃ᵃⁱ[ℝ] E := U.toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ E (e 0))
  have hg_apply (z : E) : g z = U z + e 0 := by
    simp only [g, AffineIsometryEquiv.coe_trans, Function.comp_apply,
      LinearIsometryEquiv.coe_toAffineIsometryEquiv, AffineIsometryEquiv.coe_constVAdd,
      vadd_eq_add]
    rw [add_comm]
  have hmem_U (z : E) : U z ∈ e.linear '' Metric.ball (0 : E) 1 ↔ z ∈ openEllipsoid a := by
    have heq_norm : ‖B (U z)‖ ^ 2 = ∑ i : Fin d, (z i / a i) ^ 2 := by
      have hUz : U z = ∑ i : Fin d, z i • b i := by simpa [U] using (b.sum_repr_symm z).symm
      have hQb (i : Fin d) : Q (b i) = (a i ^ 2)⁻¹ • b i := by
        have hbi : b i = b' (Fin.rev i) := by
          simp [b, OrthonormalBasis.reindex_apply, Fin.revPerm]
        rw [hbi, show Q (b' (Fin.rev i)) = μ (Fin.rev i) • b' (Fin.rev i) from
          hQ_symm.apply_eigenvectorBasis hdim (Fin.rev i)]
        congr 1; simp only [a, inv_pow, Real.sq_sqrt (hμ_pos (Fin.rev i)).le, inv_inv]
      calc ‖B (U z)‖ ^ 2 = ⟪U z, Q (U z)⟫_ℝ := by
            simp only [Q, LinearMap.coe_comp, Function.comp_apply]
            rw [B.adjoint_inner_right, real_inner_self_eq_norm_sq]
        _ = ⟪∑ i : Fin d, z i • b i, ∑ j : Fin d, z j • Q (b j)⟫_ℝ := by
            rw [hUz, map_sum]; simp_rw [map_smul]
        _ = ∑ i : Fin d, z i * ∑ j : Fin d, z j * ⟪b i, Q (b j)⟫_ℝ := by
            simp_rw [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
              Finset.mul_sum]
        _ = ∑ i : Fin d, z i * (z i * (a i ^ 2)⁻¹) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
            rw [Finset.sum_eq_single i]
            · rw [hQb i, real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i,
                one_pow, mul_one]
            · intro j _ hji
              rw [hQb j, real_inner_smul_right, b.orthonormal.2 hji.symm, mul_zero, mul_zero]
            · intro hi; exact False.elim (hi (Finset.mem_univ i))
        _ = ∑ i : Fin d, (z i / a i) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [div_pow]; ring
    rw [mem_openEllipsoid, ← heq_norm]
    refine ⟨fun ⟨x, hx, hxz⟩ ↦ ?_, fun hlt ↦ ⟨B (U z), ?_, e.linear.apply_symm_apply (U z)⟩⟩
    · rw [Metric.mem_ball, dist_zero_right] at hx
      rw [show B (U z) = x by
        change e.linear.symm (U z) = x; rw [← hxz, e.linear.symm_apply_apply]]
      nlinarith [norm_nonneg x]
    · rw [Metric.mem_ball, dist_zero_right]; nlinarith [norm_nonneg (B (U z))]
  refine ⟨g, a, ha_pos, ha_anti, ?_⟩
  ext y; simp only [Set.mem_image]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun ⟨z, hz, hzy⟩ ↦ ?_⟩
  · refine ⟨U.symm (e.linear x), (hmem_U _).mp (by rw [U.apply_symm_apply]; exact ⟨x, hx, rfl⟩),
      ?_⟩
    rw [← hxy, hg_apply, U.apply_symm_apply, ← affineEquiv_apply e x]
  · obtain ⟨x, hx, hxz⟩ := (hmem_U z).mpr hz
    exact ⟨x, hx, by rw [← hzy, affineEquiv_apply, hxz, hg_apply]⟩

/-- **Maximal John ellipsoid in axis-aligned form**: for every nonempty open bounded convex set
`Ω` in `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`), there exist `g : E ≃ᵃⁱ[ℝ] E` and positive antitone
semi-axes `a` such that `g '' closedEllipsoid ((d : ℝ)⁻¹ • a)` is the John ellipsoid of
`closure Ω`, with `g '' openEllipsoid ((d : ℝ)⁻¹ • a) ⊆ Ω` and `Ω ⊆ g '' openEllipsoid a`. -/
theorem exists_affineIsometryEquiv_maximal_john_ellipsoid {d : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hconv : Convex ℝ Ω) (hne : Ω.Nonempty) :
    ∃ (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d)) (a : Fin d → ℝ),
      (∀ i, 0 < a i) ∧ Antitone a ∧
      IsJohnEllipsoid (closure Ω) (g '' closedEllipsoid ((d : ℝ)⁻¹ • a)) ∧
      g '' openEllipsoid ((d : ℝ)⁻¹ • a) ⊆ Ω ∧
      Ω ⊆ g '' openEllipsoid a := by
  let E := EuclideanSpace ℝ (Fin d)
  have hK_comp : IsCompact (closure Ω) := hbdd.isCompact_closure
  have hK_int : (interior (closure Ω)).Nonempty := by
    rwa [interior_closure_eq_of_isOpen_convex hopen hconv]
  obtain ⟨e, he_john⟩ := exists_affineEquiv_isAffineJohnPosition hK_comp hK_int
  have houter : e '' closure Ω ⊆ Metric.closedBall (0 : E) (d : ℝ) := by
    simpa [finrank_euclideanSpace_fin] using he_john.subset_closedBall_finrank
      (hconv.closure.affine_image e.toAffineMap)
      (hK_comp.image (affineEquivHomeomorph e).continuous)
  have hjohn_S : IsJohnEllipsoid (closure Ω) (e.symm '' Metric.closedBall (0 : E) 1) :=
    ⟨e, he_john, rfl⟩
  obtain ⟨g, b, hb_pos, hb_anti, hball_eq⟩ := exists_affineIsometryEquiv_eq_openEllipsoid e.symm
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  let a : Fin d → ℝ := (d : ℝ) • b
  have ha_pos : ∀ i, 0 < a i := fun i ↦ mul_pos hd_pos (hb_pos i)
  have ha_anti : Antitone a := fun i j hij ↦ mul_le_mul_of_nonneg_left (hb_anti hij) hd_pos.le
  have hba : (d : ℝ)⁻¹ • a = b := by ext i; simp [a, inv_mul_cancel_left₀ hd_pos.ne']
  have hclosed_eq : e.symm '' Metric.closedBall (0 : E) 1 = g '' closedEllipsoid b := by
    change (affineEquivHomeomorph e.symm) '' Metric.closedBall (0 : E) 1 =
      g.toHomeomorph '' closedEllipsoid b
    rw [← closure_ball (0 : E) one_ne_zero, (affineEquivHomeomorph e.symm).image_closure,
      ← closure_openEllipsoid hb_pos, g.toHomeomorph.image_closure]
    exact congrArg closure hball_eq
  have hg0 : g 0 = e.symm 0 := by
    let T : E ≃ₗ[ℝ] E := (diagLinearEquiv hb_pos).trans g.linearIsometryEquiv.toLinearEquiv
    have hT_eq : g '' closedEllipsoid b = (fun x ↦ T x + g 0) '' Metric.closedBall (0 : E) 1 := by
      rw [closedEllipsoid_eq_image_closedBall hb_pos, ← Set.image_comp]
      exact Set.image_congr fun x _ ↦ affineEquiv_apply g.toAffineEquiv _
    have he_eq : e.symm '' Metric.closedBall (0 : E) 1 =
        (fun x ↦ e.symm.linear x + e.symm 0) '' Metric.closedBall (0 : E) 1 :=
      Set.image_congr fun x _ ↦ affineEquiv_apply e.symm x
    exact (IsEllipsoid.center_unique (he_eq.symm.trans (hclosed_eq.trans hT_eq))).symm
  have himg_aff (A : E ≃ᵃ[ℝ] E) (r : ℝ) (S : Set E) :
      A '' (r • S) = A 0 +ᵥ (r • (A.linear '' S)) := by
    ext y; simp only [Set.mem_image, Set.mem_vadd_set, Set.mem_smul_set, vadd_eq_add]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨r • A.linear x, ⟨A.linear x, ⟨x, hx, rfl⟩, rfl⟩, by
        rw [affineEquiv_apply A (r • x), A.linear.map_smul r x, add_comm]⟩
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      exact ⟨r • x, ⟨x, hx, rfl⟩, by
        rw [affineEquiv_apply A (r • x), A.linear.map_smul r x, add_comm]⟩
  have hlin_eq : e.symm.linear '' Metric.closedBall (0 : E) 1 =
      g.linearIsometryEquiv '' closedEllipsoid b := by
    have htrans := congrArg (fun S : Set E ↦ (-e.symm 0) +ᵥ S) hclosed_eq
    have hL := himg_aff e.symm 1 (Metric.closedBall (0 : E) 1)
    have hR := himg_aff g.toAffineEquiv 1 (closedEllipsoid b)
    change g '' (1 • closedEllipsoid b) =
      g 0 +ᵥ (1 • (g.linearIsometryEquiv '' closedEllipsoid b)) at hR
    simp only [one_smul] at hL hR; rw [hL, hR, hg0] at htrans
    simpa [vadd_vadd] using htrans
  have houter_ball :
      Metric.closedBall (0 : E) (d : ℝ) = (d : ℝ) • Metric.closedBall (0 : E) 1 := by
    rw [smul_unitClosedBall, Real.norm_natCast]
  have hclosed_outer : e.symm '' Metric.closedBall (0 : E) (d : ℝ) = g '' closedEllipsoid a := by
    have h1 := himg_aff e.symm (d : ℝ) (Metric.closedBall (0 : E) 1)
    have h2 := himg_aff g.toAffineEquiv (d : ℝ) (closedEllipsoid b)
    change g '' ((d : ℝ) • closedEllipsoid b) =
      g 0 +ᵥ ((d : ℝ) • (g.linearIsometryEquiv '' closedEllipsoid b)) at h2
    rw [← houter_ball] at h1; rw [← closedEllipsoid_smul hd_pos] at h2; rw [h1, h2, hg0, hlin_eq]
  refine ⟨g, a, ha_pos, ha_anti, by rwa [hba, ← hclosed_eq], ?_, ?_⟩
  · rw [hba]
    have hsub_cl : g '' closedEllipsoid b ⊆ closure Ω := by
      rw [← hclosed_eq]; exact hjohn_S.subset
    have hinter : interior (g.toHomeomorph '' closedEllipsoid b) ⊆ interior (closure Ω) :=
      interior_mono hsub_cl
    rwa [interior_closure_eq_of_isOpen_convex hopen hconv, ← g.toHomeomorph.image_interior,
      interior_closedEllipsoid hb_pos] at hinter
  · have hK_outer : closure Ω ⊆ g '' closedEllipsoid a := by
      rw [← hclosed_outer]; exact fun y hy ↦ ⟨e y, houter ⟨y, hy, rfl⟩, e.symm_apply_apply y⟩
    have hinter : interior Ω ⊆ interior (g.toHomeomorph '' closedEllipsoid a) :=
      interior_mono (subset_closure.trans hK_outer)
    rwa [hopen.interior_eq, ← g.toHomeomorph.image_interior, interior_closedEllipsoid ha_pos] at
      hinter

/-- **John ellipsoid sandwiching in axis-aligned form**: for every nonempty open bounded convex
set `Ω` in `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`), there exist an affine isometry equivalence `g`
and positive antitone semi-axes `a` such that
`g '' openEllipsoid ((d : ℝ)⁻¹ • a) ⊆ Ω ∧ Ω ⊆ g '' openEllipsoid a`. -/
theorem exists_affineIsometryEquiv_john_ellipsoid {d : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hconv : Convex ℝ Ω) (hne : Ω.Nonempty) :
    ∃ (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d)) (a : Fin d → ℝ),
      (∀ i, 0 < a i) ∧ Antitone a ∧
      g '' openEllipsoid ((d : ℝ)⁻¹ • a) ⊆ Ω ∧
      Ω ⊆ g '' openEllipsoid a := by
  obtain ⟨g, a, ha_pos, ha_anti, -, h_in, h_out⟩ :=
    exists_affineIsometryEquiv_maximal_john_ellipsoid hopen hbdd hconv hne
  exact ⟨g, a, ha_pos, ha_anti, h_in, h_out⟩

end SpectralAndJohn

/-! ### 3. Homothetic Sandwiching under Hausdorff Convergence -/

section HomotheticHausdorff

/-- **Homothetic sandwiching under Hausdorff convergence**: if `K` is compact and convex with
`Metric.closedBall 0 r₀ ⊆ K` (`0 < r₀`) and `Kseq n` are nonempty compact convex sets converging
to `K` in `Metric.hausdorffDist`, then for every `ε ∈ (0, 1)`, eventually
`(1 - ε) • K ⊆ Kseq n` and `Kseq n ⊆ (1 + ε) • K`. -/
theorem exists_homothetic_sandwich_of_tendsto_hausdorffDist {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hball : Metric.closedBall (0 : E) r₀ ⊆ K)
    {Kseq : ℕ → Set E}
    (hKseq_comp : ∀ n, IsCompact (Kseq n))
    (hKseq_conv : ∀ n, Convex ℝ (Kseq n))
    (hKseq_ne : ∀ n, (Kseq n).Nonempty)
    (htend : Tendsto (fun n ↦ Metric.hausdorffDist (Kseq n) K) atTop (𝓝 0)) :
    ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      ∀ᶠ n in atTop, (1 - ε) • K ⊆ Kseq n ∧ Kseq n ⊆ (1 + ε) • K := by
  intro ε hε
  have hK_ne : K.Nonempty := ⟨0, hball (Metric.mem_closedBall_self hr₀.le)⟩
  let KB : ConvexBody E := ⟨K, hK_conv, hK_comp, hK_ne⟩
  have h_sup_ge : ∀ f : StrongDual ℝ E, r₀ * ‖f‖ ≤ KB.supportFun f := fun f ↦ by
    have hKB0 : 0 ≤ KB.supportFun f := by
      simpa using KB.apply_le_supportFun f (hball (Metric.mem_closedBall_self hr₀.le))
    have hbound : ∀ x : E, ‖f x‖ ≤ (KB.supportFun f / r₀) * ‖x‖ := fun x ↦ by
      by_cases hx : x = 0; · simp [hx]
      have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hratio : 0 < r₀ / ‖x‖ := div_pos hr₀ hnx
      have hmem (s : ℝ) (hs : |s| = r₀ / ‖x‖) : s • x ∈ K := hball <| by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, hs, div_mul_cancel₀ _ hnx.ne']
      have h1 : (r₀ / ‖x‖) * f x ≤ KB.supportFun f := by
        simpa [map_smul, smul_eq_mul] using KB.apply_le_supportFun f (hmem _ (abs_of_pos hratio))
      have h2 : -(r₀ / ‖x‖) * f x ≤ KB.supportFun f := by
        rw [← smul_eq_mul, ← map_smul]
        exact KB.apply_le_supportFun f (hmem _ (by rw [abs_neg, abs_of_pos hratio]))
      have habs : (r₀ / ‖x‖) * ‖f x‖ ≤ KB.supportFun f := by
        rw [Real.norm_eq_abs, ← abs_of_pos hratio, ← abs_mul, abs_le]; exact ⟨by linarith, h1⟩
      calc ‖f x‖ = (‖x‖ / r₀) * ((r₀ / ‖x‖) * ‖f x‖) := by field_simp [hr₀.ne', hnx.ne']
        _ ≤ (‖x‖ / r₀) * KB.supportFun f := mul_le_mul_of_nonneg_left habs (by positivity)
        _ = (KB.supportFun f / r₀) * ‖x‖ := by ring
    have hf_le := f.opNorm_le_bound (div_nonneg hKB0 hr₀.le) hbound
    rw [le_div_iff₀ hr₀] at hf_le; linarith
  set δ : ℝ := ε * r₀
  filter_upwards [htend.eventually (gt_mem_nhds (mul_pos hε.1 hr₀))] with n hn
  have hfin_nK : Metric.hausdorffEDist (Kseq n) K ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (hKseq_ne n) hK_ne
      (hKseq_comp n).isBounded hK_comp.isBounded
  have hsup_dist (A B : ConvexBody E) (hAB : Metric.hausdorffDist (A : Set E) B < δ)
      (hfin : Metric.hausdorffEDist (A : Set E) B ≠ ⊤) (f : StrongDual ℝ E) :
      A.supportFun f ≤ B.supportFun f + δ * ‖f‖ := by
    obtain ⟨a, ha⟩ := A.exists_mem_supportFace f; rw [ConvexBody.mem_supportFace] at ha
    obtain ⟨b, hbB, hab⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt ha.1 hAB hfin
    have hdiff : f a - f b ≤ δ * ‖f‖ := by
      rw [← map_sub]
      exact (le_abs_self _).trans ((f.le_opNorm _).trans <| by
        rw [mul_comm, ← dist_eq_norm]; exact mul_le_mul_of_nonneg_right hab.le (norm_nonneg f))
    linarith [ha.2, B.apply_le_supportFun f hbB]
  let An : ConvexBody E := ⟨Kseq n, hKseq_conv n, hKseq_comp n, hKseq_ne n⟩
  have hge (f : StrongDual ℝ E) : δ * ‖f‖ ≤ ε * KB.supportFun f :=
    calc δ * ‖f‖ = ε * (r₀ * ‖f‖) := by simp only [δ]; ring
      _ ≤ ε * KB.supportFun f := mul_le_mul_of_nonneg_left (h_sup_ge f) hε.1.le
  refine ⟨?_, ?_⟩
  · change ((1 - ε) • (KB : Set E)) ⊆ (An : Set E)
    rw [← ConvexBody.coe_smul]
    refine ConvexBody.coe_subset_iff_forall_supportFun_le.mpr fun f ↦ ?_
    rw [ConvexBody.supportFun_smul_eq_mul_of_nonneg (sub_nonneg.mpr hε.2.le)]
    linarith [hsup_dist KB An (by rwa [Metric.hausdorffDist_comm])
      (by rwa [Metric.hausdorffEDist_comm]) f, hge f]
  · change (An : Set E) ⊆ ((1 + ε) • (KB : Set E))
    rw [← ConvexBody.coe_smul]
    refine ConvexBody.coe_subset_iff_forall_supportFun_le.mpr fun f ↦ ?_
    rw [ConvexBody.supportFun_smul_eq_mul_of_nonneg (by linarith [hε.1])]
    linarith [hsup_dist An KB hn hfin_nK f, hge f]

end HomotheticHausdorff

/-! ### 4. Inradius–Perimeter and Inradius–Diameter Volume Bounds -/

section InradiusPerimeterBounds

private lemma norm_inv_smul_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : E} (hw : w ≠ 0) : ‖‖w‖⁻¹ • w‖ = 1 := by
  have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnw.le), inv_mul_cancel₀ hnw.ne']

private lemma toDual_symm_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : StrongDual ℝ E) (y : E) :
    ⟪y, (InnerProductSpace.toDual ℝ E).symm f⟫_ℝ = f y := by
  rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]

private lemma bddAbove_inradius {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {A : Set E} (hA : Bornology.IsBounded A) :
    BddAbove {r : ℝ | 0 < r ∧ ∃ x ∈ A, Metric.ball x r ⊆ A} :=
  ⟨Metric.diam A / 2, fun _ ⟨_, _, _, hs⟩ ↦ by linarith [two_mul_le_diam_of_ball_subset hA hs]⟩

private lemma inner_unit_le_innerSupportFun {d : ℕ}
    (KB : ConvexBody (EuclideanSpace ℝ (Fin d))) {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ KB)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) : r ≤ KB.innerSupportFun u := by
  have hmem : r • u ∈ (KB : Set _) := hball <| by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr.le, hu, mul_one]
  calc r = ⟪r • u, u⟫_ℝ := by
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
    _ ≤ KB.innerSupportFun u := KB.inner_le_innerSupportFun u hmem

private lemma mem_mk_orthogonal_singleton_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v : E} (hv : ‖v‖ = 1) (s : ℝ) (y : E) :
    y ∈ AffineSubspace.mk' (s • v +ᵥ (0 : E)) (ℝ ∙ v)ᗮ ↔ ⟪y, v⟫_ℝ = s := by
  rw [AffineSubspace.mem_mk', Submodule.mem_orthogonal_singleton_iff_inner_right,
    vadd_eq_add, add_zero, vsub_eq_sub, real_inner_comm, inner_sub_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, hv, one_pow, mul_one, sub_eq_zero]

private lemma euclideanHausdorffMeasure_two_hyperplanes_eq_zero {d : ℕ}
    {u v : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hne : u ≠ v)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    μHE[d - 1] {x : EuclideanSpace ℝ (Fin d) | ⟪x, u⟫_ℝ = a ∧ ⟪x, v⟫_ℝ = b} = 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  let S : Set E := {x | ⟪x, u⟫_ℝ = a ∧ ⟪x, v⟫_ℝ = b}
  rcases S.eq_empty_or_nonempty with hS | ⟨p₀, hp₀u, hp₀v⟩
  · change μHE[d - 1] S = 0; rw [hS, measure_empty]
  · have hneg : u ≠ -v := by
      rintro rfl; have : -⟪p₀, v⟫_ℝ = a := by simpa [inner_neg_right] using hp₀u
      linarith
    have hli : LinearIndependent ℝ ![u, v] := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at hc
      have hcu : c 0 • u = (-c 1) • v := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hc
      have hnorm : |c 0| = |c 1| := by
        simpa [norm_smul, hu, hv, Real.norm_eq_abs, abs_neg] using congrArg norm hcu
      by_cases hc0 : c 0 = 0
      · have hc1 : c 1 = 0 := abs_eq_zero.mp (by simpa [hc0] using hnorm.symm)
        intro k; fin_cases k <;> assumption
      · exfalso
        have huv : u = (-c 1 / c 0) • v := by
          calc u = (c 0)⁻¹ • (c 0 • u) := (inv_smul_smul₀ hc0 u).symm
            _ = (-c 1 / c 0) • v := by rw [hcu, smul_smul, div_eq_inv_mul, mul_comm]
        have habs : |-c 1 / c 0| = 1 := by
          rw [abs_div, abs_neg]; exact (div_eq_one_iff_eq (abs_ne_zero.mpr hc0)).mpr hnorm.symm
        rcases (abs_eq zero_le_one).mp habs with h1 | h1
        · exact hne (by rwa [h1, one_smul] at huv)
        · exact hneg (by rwa [h1, neg_one_smul] at huv)
    let W : Submodule ℝ E := Submodule.span ℝ (Set.range ![u, v])
    have hW_dim : Module.finrank ℝ W = 2 := by simpa [W] using finrank_span_eq_card hli
    have hsub : S ⊆ (AffineSubspace.mk' p₀ Wᗮ : Set E) := fun x hx ↦ by
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_orthogonal]
      rintro w hw; rw [Submodule.mem_span_range_iff_exists_fun] at hw; obtain ⟨c, rfl⟩ := hw
      rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_sub_right,
        inner_sub_right, real_inner_comm x u, real_inner_comm p₀ u, real_inner_comm x v,
        real_inner_comm p₀ v, hx.1, hp₀u, hx.2, hp₀v]
      ring
    have hdir : (affineSpan ℝ S).direction ≤ Wᗮ := by
      simpa [AffineSubspace.direction_mk'] using
        AffineSubspace.direction_le (affineSpan_le.mpr hsub)
    have hdim_ortho : Module.finrank ℝ Wᗮ + 2 = d := by
      have hsum := W.finrank_add_finrank_orthogonal
      rw [hW_dim, finrank_euclideanSpace_fin] at hsum; omega
    have hdir_le : Module.finrank ℝ (affineSpan ℝ S).direction ≤ d - 2 :=
      (Submodule.finrank_mono hdir).trans (by omega)
    have hdimH : dimH S < (((d - 1 : ℕ) : ℝ≥0) : ℝ≥0∞) :=
      (Convex.dimH_le_finrank_direction_affineSpan.trans (Nat.cast_le.mpr hdir_le)).trans_lt
        (Nat.cast_lt.mpr (by omega))
    have hH0 : μH[(((d - 1 : ℕ) : ℝ≥0) : ℝ)] S = 0 := hausdorffMeasure_of_dimH_lt hdimH
    rw [NNReal.coe_natCast] at hH0; change μHE[d - 1] S = 0
    simp [Measure.euclideanHausdorffMeasure_def, hH0]

private lemma measure_iUnion_fin_eq_sum_of_inter_null {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {m : ℕ} (F : Fin m → Set α) (hmeas : ∀ j, MeasurableSet (F j))
    (hinter : ∀ i j, i ≠ j → μ (F i ∩ F j) = 0) :
    μ (⋃ j : Fin m, F j) = ∑ j : Fin m, μ (F j) := by
  classical
  have hS : ∀ S : Finset (Fin m), μ (⋃ j ∈ S, F j) = ∑ j ∈ S, μ (F j) := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert k S hkS ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert hkS]
      have hadd := measure_union_add_inter' (hmeas k) (⋃ j ∈ S, F j) (μ := μ)
      have hinter_null : μ (F k ∩ ⋃ j ∈ S, F j) = 0 := by
        rw [Set.inter_iUnion₂]
        exact (measure_biUnion_null_iff S.countable_toSet).2 fun j hj ↦
          hinter k j (fun hkj ↦ hkS (hkj ▸ hj))
      rwa [hinter_null, add_zero, ih] at hadd
  simpa using hS Finset.univ

private lemma exists_sphere_net {d : ℕ} [NeZero d] {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (ν : Fin m → EuclideanSpace ℝ (Fin d)),
      0 < m ∧ Function.Injective ν ∧ (∀ j, ‖ν j‖ = 1) ∧
        ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 → ∃ j, ‖u - ν j‖ < ε := by
  let E := EuclideanSpace ℝ (Fin d)
  let S : Set E := Metric.sphere (0 : E) 1
  obtain ⟨t, hcov⟩ := (isCompact_sphere (0 : E) 1).elim_finite_subcover
    (fun u : S ↦ Metric.ball u.val ε) (fun _ ↦ isOpen_ball)
    (fun x hx ↦ Set.mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self hε⟩)
  let e : Fin t.card ≃ t := t.equivFin.symm
  let ν : Fin t.card → E := fun j ↦ (e j).val.val
  have ht_ne : t.Nonempty := by
    have he₀ : EuclideanSpace.single (0 : Fin d) (1 : ℝ) ∈ S := by
      rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]; simp
    obtain ⟨u, hu, -⟩ := Set.mem_iUnion₂.1 (hcov he₀)
    exact ⟨u, hu⟩
  refine ⟨t.card, ν, ht_ne.card_pos,
    Subtype.coe_injective.comp (Subtype.coe_injective.comp e.injective),
    fun j ↦ ?_, fun u hu ↦ ?_⟩
  · have hj : (e j).val.val ∈ Metric.sphere (0 : E) 1 := (e j).val.property
    rwa [Metric.mem_sphere, dist_zero_right] at hj
  · obtain ⟨v, hv, huv⟩ := Set.mem_iUnion₂.1 (hcov (by simpa [S] using hu))
    exact ⟨e.symm ⟨v, hv⟩, by simpa [ν, dist_eq_norm] using huv⟩

private lemma inradius_mono_of_isBounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {A B : Set E} (hAB : A ⊆ B) (hB : Bornology.IsBounded B) :
    inradius A ≤ inradius B := by
  rw [inradius_def, inradius_def]
  rcases Set.eq_empty_or_nonempty {r : ℝ | 0 < r ∧ ∃ x ∈ A, Metric.ball x r ⊆ A} with h | h
  · rw [h, Real.sSup_empty]; exact Real.sSup_nonneg fun _ hr ↦ hr.1.le
  · exact csSup_le h fun r ⟨hr, x, hx, hsub⟩ ↦
      le_csSup (bddAbove_inradius hB) ⟨hr, x, hAB hx, hsub.trans hAB⟩

private lemma volume_real_le_mul_perimeter_of_ball {d : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hconv : Convex ℝ Ω) (hne : Ω.Nonempty)
    (hball : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (inradius Ω) ⊆ Ω) :
    volume.real Ω ≤ inradius Ω * (TauCeti.perimeter volume ⊤ Ω).toReal := by
  let E := EuclideanSpace ℝ (Fin d)
  set r : ℝ := inradius Ω
  have hr_pos : 0 < r := inradius_pos_of_isOpen hopen hne hbdd
  let K : Set E := closure Ω
  have hK_comp : IsCompact K := hbdd.isCompact_closure
  have hball_K : Metric.closedBall (0 : E) r ⊆ K := by
    rw [← closure_ball (0 : E) hr_pos.ne']; exact closure_mono hball
  obtain ⟨R', hR'⟩ := hK_comp.isBounded.subset_closedBall 0
  set R : ℝ := max R' r
  have hR_pos : 0 < R := lt_of_lt_of_le hr_pos (le_max_right R' r)
  have hK_ball : K ⊆ Metric.closedBall 0 R :=
    hR'.trans (Metric.closedBall_subset_closedBall (le_max_left R' r))
  let KB : ConvexBody E := ⟨K, hconv.closure, hK_comp, hne.closure⟩
  let h : E → ℝ := KB.innerSupportFun
  have hh_ge : ∀ u : E, ‖u‖ = 1 → r ≤ h u := fun _ hu ↦
    inner_unit_le_innerSupportFun KB hr_pos hball_K hu
  have hh_le : ∀ u : E, ‖u‖ = 1 → h u ≤ R := fun u hu ↦
    KB.innerSupportFun_le_iff.mpr fun x hx ↦ (real_inner_le_norm x u).trans <| by
      simpa [hu] using
        mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp (hK_ball hx)) (norm_nonneg u)
  have hh_lip : ∀ u v : E, |h u - h v| ≤ R * ‖u - v‖ := by
    have hdir (u v : E) : h u - h v ≤ R * ‖u - v‖ := by
      obtain ⟨x, hx, _⟩ := KB.exists_mem_inner_eq_innerSupportFun u
      calc h u - h v ≤ ⟪x, u - v⟫_ℝ := by
            rw [inner_sub_right]; linarith [KB.inner_le_innerSupportFun v hx]
        _ ≤ ‖x‖ * ‖u - v‖ := real_inner_le_norm x (u - v)
        _ ≤ R * ‖u - v‖ :=
            mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp (hK_ball hx)) (norm_nonneg _)
    exact fun u v ↦ abs_sub_le_iff.mpr ⟨hdir u v, by simpa [norm_sub_rev] using hdir v u⟩
  have hstep : ∀ n : ℕ, volume.real Ω ≤
      r * (1 + (3 * R / r) * (1 / ((n : ℝ) + 3))) ^ d *
        (TauCeti.perimeter volume ⊤ Ω).toReal := by
    intro n
    set ε : ℝ := 1 / ((n : ℝ) + 3)
    have hε_pos : 0 < ε := by positivity
    have hε_lt : ε < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
    set t : ℝ := 1 + (3 * R / r) * ε
    have ht_pos : 0 < t := by positivity
    obtain ⟨m, ν, hm_pos, hν_inj, hν_norm, hν_net⟩ := exists_sphere_net (d := d) hε_pos
    have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm_pos
    let P : Set E := ⋂ j : Fin m, {x | ⟪x, ν j⟫_ℝ ≤ h (ν j)}
    let Q : Set E := ⋂ j : Fin m, {x | ⟪x, ν j⟫_ℝ < h (ν j)}
    let F : Fin m → Set E := fun j ↦ {x ∈ P | ⟪x, ν j⟫_ℝ = h (ν j)}
    let C : Fin m → Set E :=
      fun j ↦ {x ∈ Q | ∀ i : Fin m, h (ν j) - ⟪x, ν j⟫_ℝ ≤ h (ν i) - ⟪x, ν i⟫_ℝ}
    have hΩQ : Ω ⊆ Q := fun x hx ↦ Set.mem_iInter.mpr fun j ↦ by
      obtain ⟨δ, hδ, hx_ball⟩ := Metric.isOpen_iff.mp hopen x hx
      have hpt : x + (δ / 2) • ν j ∈ Ω := hx_ball <| by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hν_norm j, mul_one,
          Real.norm_of_nonneg (half_pos hδ).le]; exact half_lt_self hδ
      have hle := KB.inner_le_innerSupportFun (ν j) (subset_closure hpt)
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν_norm j,
        one_pow, mul_one] at hle
      change ⟪x, ν j⟫_ℝ < h (ν j); linarith
    have hQP : Q ⊆ P := Set.iInter_mono fun _ _ hx ↦ (Set.mem_ofPred.mp hx).le
    have hQ_open : IsOpen Q := isOpen_iInter_of_finite fun _ ↦
      isOpen_lt (continuous_id.inner continuous_const) continuous_const
    have hQ_conv : Convex ℝ Q := convex_iInter fun _ ↦ convex_halfSpace_lt
      ⟨fun _ _ ↦ inner_add_left _ _ _, fun _ _ ↦ real_inner_smul_left _ _ _⟩ _
    have hP_closed : IsClosed P := isClosed_iInter fun _ ↦
      isClosed_le (continuous_id.inner continuous_const) continuous_const
    have hP_bdd : ∀ x ∈ P, ‖x‖ ≤ 2 * R := fun x hx ↦ by
      by_cases hx0 : x = 0; · rw [hx0, norm_zero]; positivity
      have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      obtain ⟨j, hj⟩ := hν_net (‖x‖⁻¹ • x) (norm_inv_smul_norm hx0)
      have hxu : ⟪x, ‖x‖⁻¹ • x⟫_ℝ = ‖x‖ := by
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ hnx.ne', one_mul]
      have hdiff : ⟪x, ‖x‖⁻¹ • x - ν j⟫_ℝ ≤ ‖x‖ * ε :=
        (real_inner_le_norm x _).trans (mul_le_mul_of_nonneg_left hj.le hnx.le)
      have hsplit : ⟪x, ‖x‖⁻¹ • x⟫_ℝ = ⟪x, ν j⟫_ℝ + ⟪x, ‖x‖⁻¹ • x - ν j⟫_ℝ := by
        rw [← inner_add_right, add_sub_cancel]
      have := (Set.mem_iInter.mp hx j).trans (hh_le (ν j) (hν_norm j))
      linarith [mul_le_mul_of_nonneg_left hε_lt.le hnx.le]
    have hP_sub : P ⊆ t • K := fun x hx ↦ by
      refine Set.mem_smul_set.mpr ⟨t⁻¹ • x, ?_, smul_inv_smul₀ ht_pos.ne' x⟩
      by_contra hnot
      obtain ⟨f, c, hfK, hfx⟩ :=
        geometric_hahn_banach_closed_point hconv.closure hK_comp.isClosed hnot
      let w : E := (InnerProductSpace.toDual ℝ E).symm f
      have hc0 : 0 < c := by simpa using hfK 0 (hball_K (Metric.mem_closedBall_self hr_pos.le))
      have hw_ne : w ≠ 0 := fun hw0 ↦ by
        have := hc0.trans hfx
        rw [← toDual_symm_inner f, show (InnerProductSpace.toDual ℝ E).symm f = 0 from hw0,
          inner_zero_right] at this
        linarith
      have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
      let u : E := ‖w‖⁻¹ • w
      have hu : ‖u‖ = 1 := norm_inv_smul_norm hw_ne
      have hhu : h u ≤ ‖w‖⁻¹ * c := KB.innerSupportFun_le_iff.mpr fun y hy ↦ by
        rw [real_inner_smul_right, toDual_symm_inner]
        exact (mul_lt_mul_of_pos_left (hfK y hy) (inv_pos.mpr hnw)).le
      have htx : ‖w‖⁻¹ * c < t⁻¹ * ⟪x, u⟫_ℝ := by
        calc ‖w‖⁻¹ * c < ‖w‖⁻¹ * ⟪t⁻¹ • x, w⟫_ℝ := by
              rw [toDual_symm_inner]; exact mul_lt_mul_of_pos_left hfx (inv_pos.mpr hnw)
          _ = t⁻¹ * ⟪x, u⟫_ℝ := by simp [u, real_inner_smul_right, real_inner_smul_left]; ring
      have hthu : t * h u < ⟪x, u⟫_ℝ := (lt_inv_mul_iff₀ ht_pos).mp (lt_of_le_of_lt hhu htx)
      obtain ⟨j, hj⟩ := hν_net u hu
      have h2 : h (ν j) ≤ h u + R * ε := by
        have had := (abs_le.mp (hh_lip (ν j) u)).2
        rw [norm_sub_rev] at had; linarith [mul_le_mul_of_nonneg_left hj.le hR_pos.le]
      have h3 : ⟪x, u - ν j⟫_ℝ ≤ (2 * R) * ε := (real_inner_le_norm x _).trans
        (mul_le_mul (hP_bdd x hx) hj.le (norm_nonneg _) (by positivity))
      have hsplit : ⟪x, u⟫_ℝ = ⟪x, ν j⟫_ℝ + ⟪x, u - ν j⟫_ℝ := by
        rw [← inner_add_right, add_sub_cancel]
      have hthu_ge : h u + 3 * R * ε ≤ t * h u := by
        have := mul_le_mul_of_nonneg_left (hh_ge u hu) (by positivity : 0 ≤ (3 * R / r) * ε)
        have : (3 * R / r) * ε * r = 3 * R * ε := by field_simp [hr_pos.ne']
        linarith [show t * h u = h u + (3 * R / r) * ε * h u by simp only [t]; ring]
      have hxj : ⟪x, ν j⟫_ℝ ≤ h (ν j) := Set.mem_iInter.mp hx j
      linarith
    have hQ_sub_tΩ : Q ⊆ t • Ω := by
      have hint : Q ⊆ interior (closure (t • Ω)) := by
        rw [← hQ_open.interior_eq]
        exact interior_mono (hQP.trans (hP_sub.trans (closure_smul₀' ht_pos.ne' Ω).symm.subset))
      rwa [interior_closure_eq_of_isOpen_convex (hopen.smul₀ ht_pos.ne') (hconv.smul t)] at hint
    have hbdd_tΩ : Bornology.IsBounded (t • Ω) :=
      (hK_comp.smul t).isBounded.subset (smul_set_mono subset_closure)
    have hinr_Q : inradius Q ≤ t * r :=
      (inradius_mono_of_isBounded hQ_sub_tΩ hbdd_tΩ).trans_eq (inradius_smul ht_pos Ω)
    have hcl_Q : closure Q = P := by
      refine le_antisymm (closure_minimal hQP hP_closed) fun x hx ↦
        mem_closure_iff_seq_limit.mpr ⟨fun k : ℕ ↦ (1 - 1 / ((k : ℝ) + 2)) • x, fun k ↦ ?_, ?_⟩
      · have hs0 : 0 < 1 - 1 / ((k : ℝ) + 2) :=
          sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
        refine Set.mem_iInter.mpr fun j ↦ ?_
        change ⟪(1 - 1 / ((k : ℝ) + 2)) • x, ν j⟫_ℝ < h (ν j)
        rw [real_inner_smul_left]
        have := mul_le_mul_of_nonneg_left (Set.mem_iInter.mp hx j) hs0.le
        have := mul_lt_mul_of_pos_right (show 1 - 1 / ((k : ℝ) + 2) < 1 by
            linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity])
          (lt_of_lt_of_le hr_pos (hh_ge (ν j) (hν_norm j)))
        linarith
      · have h0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [one_smul] using
          ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).smul (tendsto_const_nhds (x := x))
    have hfront_Q : frontier Q = ⋃ j : Fin m, F j := by
      ext x; rw [frontier, hcl_Q, hQ_open.interior_eq, Set.mem_sdiff, Set.mem_iUnion]
      refine ⟨fun ⟨hxP, hxQ⟩ ↦ ?_, fun ⟨j, hxP, hxj⟩ ↦ ⟨hxP, fun hxQ ↦ ?_⟩⟩
      · rw [Set.mem_iInter] at hxQ; push Not at hxQ; obtain ⟨j, hj⟩ := hxQ
        exact ⟨j, hxP, le_antisymm (Set.mem_iInter.mp hxP j) (not_lt.mp hj)⟩
      · have : ⟪x, ν j⟫_ℝ < h (ν j) := Set.mem_iInter.mp hxQ j; linarith
    have hF_meas : ∀ j : Fin m, MeasurableSet (F j) := fun _ ↦
      (hP_closed.inter (isClosed_eq (continuous_id.inner continuous_const)
        continuous_const)).measurableSet
    have hF_inter : ∀ i j : Fin m, i ≠ j → μHE[d - 1] (F i ∩ F j) = 0 := fun i j hij ↦
      measure_mono_null (s := F i ∩ F j)
        (t := {x | ⟪x, ν i⟫_ℝ = h (ν i) ∧ ⟪x, ν j⟫_ℝ = h (ν j)})
        (fun _ hx ↦ ⟨hx.1.2, hx.2.2⟩) <|
        euclideanHausdorffMeasure_two_hyperplanes_eq_zero (hν_norm i) (hν_norm j) (hν_inj.ne hij)
          (lt_of_lt_of_le hr_pos (hh_ge (ν i) (hν_norm i)))
          (lt_of_lt_of_le hr_pos (hh_ge (ν j) (hν_norm j)))
    have hQ_eq_C : Q = ⋃ j : Fin m, C j := by
      ext x; rw [Set.mem_iUnion]
      refine ⟨fun hxQ ↦ ?_, fun ⟨_, hxQ, _⟩ ↦ hxQ⟩
      obtain ⟨j, -, hj⟩ := Finset.univ.exists_min_image
        (fun i : Fin m ↦ h (ν i) - ⟪x, ν i⟫_ℝ) Finset.univ_nonempty
      exact ⟨j, hxQ, fun i ↦ hj i (Finset.mem_univ i)⟩
    have hC_dist : ∀ (j : Fin m) (x : E), x ∈ C j → h (ν j) - ⟪x, ν j⟫_ℝ ≤ t * r := by
      intro j x ⟨hxQ, hmin⟩
      set δ : ℝ := h (ν j) - ⟪x, ν j⟫_ℝ
      have hδ : 0 < δ := sub_pos.mpr (Set.mem_iInter.mp hxQ j)
      have hxball : Metric.ball x δ ⊆ Q := fun y hy ↦ Set.mem_iInter.mpr fun i ↦ by
        rw [Metric.mem_ball, dist_eq_norm] at hy; change ⟪y, ν i⟫_ℝ < h (ν i)
        have hyx : ⟪y - x, ν i⟫_ℝ < δ := (real_inner_le_norm _ _).trans_lt <| by
          simpa [hν_norm i] using hy
        have hsplit : ⟪y, ν i⟫_ℝ = ⟪x, ν i⟫_ℝ + ⟪y - x, ν i⟫_ℝ := by
          rw [← inner_add_left, add_sub_cancel]
        linarith [hmin i]
      exact (le_csSup (bddAbove_inradius (hbdd_tΩ.subset hQ_sub_tΩ))
        ⟨hδ, x, hxQ, hxball⟩).trans hinr_Q
    have hC_meas : ∀ j : Fin m, MeasurableSet (C j) := fun j ↦ by
      rw [show C j = Q ∩ ⋂ i : Fin m, {x | h (ν j) - ⟪x, ν j⟫_ℝ ≤ h (ν i) - ⟪x, ν i⟫_ℝ} by
        ext x; simp [C]]
      exact hQ_open.measurableSet.inter <| MeasurableSet.iInter fun _ ↦
        (isClosed_le (continuous_const.sub (continuous_id.inner continuous_const))
          (continuous_const.sub (continuous_id.inner continuous_const))).measurableSet
    have hC_vol : ∀ j : Fin m, volume (C j) ≤ ENNReal.ofReal (t * r) * μHE[d - 1] (F j) := by
      intro j
      have hν_ne : ν j ≠ 0 := norm_pos_iff.mp (by rw [hν_norm j]; exact one_pos)
      have hν_enorm : ‖ν j‖ₑ = 1 := by
        rw [eNorm_eq_nnNorm, ENNReal.coe_eq_one, ← NNReal.coe_inj]; exact hν_norm j
      have hlint :=
        EuclideanGeometry.euclideanHausdorffMeasure_eq_lintegral (0 : E) hν_ne (hC_meas j)
      rw [finrank_euclideanSpace_fin, hν_enorm, one_mul] at hlint
      rw [congrArg (· (C j)) (EuclideanSpace.euclideanHausdorffMeasure_eq_volume d).symm, hlint]
      have hslice : ∀ s : ℝ,
          μHE[d - 1] (C j ∩ AffineSubspace.mk' (s • ν j +ᵥ (0 : E)) (ℝ ∙ ν j)ᗮ) ≤
            (Set.Ico (h (ν j) - t * r) (h (ν j))).indicator
              (fun _ ↦ μHE[d - 1] (F j)) s := fun s ↦ by
        by_cases hs : s ∈ Set.Ico (h (ν j) - t * r) (h (ν j))
        · rw [Set.indicator_of_mem hs]
          have hsub : (fun y : E ↦ y + (h (ν j) - s) • ν j) ''
              (C j ∩ AffineSubspace.mk' (s • ν j +ᵥ (0 : E)) (ℝ ∙ ν j)ᗮ) ⊆ F j := by
            rintro _ ⟨y, ⟨hyC, hyaff⟩, rfl⟩
            have hyj := (mem_mk_orthogonal_singleton_iff (hν_norm j) s y).mp hyaff
            refine ⟨Set.mem_iInter.mpr fun i ↦ ?_, ?_⟩
            · change ⟪y + (h (ν j) - s) • ν j, ν i⟫_ℝ ≤ h (ν i)
              rw [inner_add_left, real_inner_smul_left]
              have hνji : ⟪ν j, ν i⟫_ℝ ≤ 1 := (real_inner_le_norm _ _).trans_eq <| by
                rw [hν_norm j, hν_norm i, mul_one]
              have := mul_le_of_le_one_right (sub_nonneg.mpr hs.2.le) hνji
              have := hyC.2 i; rw [hyj] at this; linarith
            · change ⟪y + (h (ν j) - s) • ν j, ν j⟫_ℝ = h (ν j)
              rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν_norm j,
                one_pow, mul_one, hyj]; ring
          rw [← (isometry_add_right ((h (ν j) - s) • ν j)).euclideanHausdorffMeasure_image
            (d := d - 1) (C j ∩ AffineSubspace.mk' (s • ν j +ᵥ (0 : E)) (ℝ ∙ ν j)ᗮ)]
          exact measure_mono hsub
        · rw [Set.indicator_of_notMem hs]
          have hemp : C j ∩ AffineSubspace.mk' (s • ν j +ᵥ (0 : E)) (ℝ ∙ ν j)ᗮ = ∅ :=
            Set.eq_empty_of_forall_notMem fun y ⟨hyC, hyaff⟩ ↦ hs <| by
              have hyj := (mem_mk_orthogonal_singleton_iff (hν_norm j) s y).mp hyaff
              exact ⟨by linarith [hyj ▸ hC_dist j y hyC], hyj ▸ Set.mem_iInter.mp hyC.1 j⟩
          rw [hemp, measure_empty]
      calc ∫⁻ s : ℝ, μHE[d - 1] (C j ∩ AffineSubspace.mk' (s • ν j +ᵥ (0 : E)) (ℝ ∙ ν j)ᗮ)
          ≤ ∫⁻ s : ℝ, (Set.Ico (h (ν j) - t * r) (h (ν j))).indicator
              (fun _ ↦ μHE[d - 1] (F j)) s := lintegral_mono hslice
        _ = ENNReal.ofReal (t * r) * μHE[d - 1] (F j) := by
              rw [lintegral_indicator measurableSet_Ico, setLIntegral_const, Real.volume_Ico,
                mul_comm]; congr 2; ring
    have htΩ_ae : t • K =ᵐ[volume] t • Ω := ae_eq_set.2
      ⟨measure_mono_null (fun y ⟨hyK, hyn⟩ ↦ by
        rw [frontier, (hopen.smul₀ ht_pos.ne').interior_eq, closure_smul₀' ht_pos.ne']
        exact ⟨hyK, hyn⟩) ((hconv.smul t).addHaar_frontier volume),
       by rw [Set.sdiff_eq_empty.2 (smul_set_mono subset_closure), measure_empty]⟩
    have hfront_smul : frontier (t • Ω) = t • frontier Ω := by
      ext y; simp only [frontier, (hopen.smul₀ ht_pos.ne').interior_eq, hopen.interior_eq,
        closure_smul₀' ht_pos.ne', Set.mem_sdiff, Set.mem_smul_set_iff_inv_smul_mem₀ ht_pos.ne']
    have hper_tK : TauCeti.perimeter volume ⊤ (t • K) =
        ENNReal.ofReal (t ^ (d - 1)) * TauCeti.perimeter volume ⊤ Ω := by
      rw [TauCeti.perimeter_congr_ae (ae_restrict_of_ae htΩ_ae),
        (hconv.smul t).perimeter_eq_euclideanHausdorffMeasure_frontier hbdd_tΩ
          (by rw [(hopen.smul₀ ht_pos.ne').interior_eq]
              exact ⟨t • hne.some, Set.smul_mem_smul_set hne.some_mem⟩),
        hconv.perimeter_eq_euclideanHausdorffMeasure_frontier hbdd
          (by rw [hopen.interior_eq]; exact hne),
        finrank_euclideanSpace_fin,
        hfront_smul, Measure.euclideanHausdorffMeasure_smul₀ (d - 1) ht_pos.ne' (frontier Ω),
        ENNReal.smul_def, smul_eq_mul, ENNReal.coe_pow, show (‖t‖₊ : ℝ≥0∞) = ENNReal.ofReal t by
          rw [ENNReal.ofReal_eq_coe_nnreal ht_pos.le]; congr 1; exact Real.nnNorm_of_nonneg
            ht_pos.le, ENNReal.ofReal_pow ht_pos.le]
    have hvol_Ω : volume Ω ≤
        ENNReal.ofReal (t * r) * (ENNReal.ofReal (t ^ (d - 1)) * TauCeti.perimeter volume ⊤ Ω) :=
      calc volume Ω ≤ volume Q := measure_mono hΩQ
        _ = volume (⋃ j : Fin m, C j) := by rw [hQ_eq_C]
        _ ≤ ∑ j : Fin m, volume (C j) := measure_iUnion_fintype_le volume C
        _ ≤ ∑ j : Fin m, ENNReal.ofReal (t * r) * μHE[d - 1] (F j) :=
              Finset.sum_le_sum fun j _ ↦ hC_vol j
        _ = ENNReal.ofReal (t * r) * TauCeti.perimeter volume ⊤ Q := by
              rw [← Finset.mul_sum,
                ← measure_iUnion_fin_eq_sum_of_inter_null _ F hF_meas hF_inter,
                ← hfront_Q, hQ_conv.perimeter_eq_euclideanHausdorffMeasure_frontier
                  (hbdd_tΩ.subset hQ_sub_tΩ) (by rw [hQ_open.interior_eq]; exact hne.mono hΩQ),
                finrank_euclideanSpace_fin]
        _ ≤ ENNReal.ofReal (t * r) * TauCeti.perimeter volume ⊤ (t • K) := by
              gcongr; exact hQ_conv.perimeter_le_of_subset (hQP.trans hP_sub)
                (hK_comp.smul t).measurableSet.nullMeasurableSet
                (hK_comp.smul t).measure_lt_top.ne
        _ = ENNReal.ofReal (t * r) *
              (ENNReal.ofReal (t ^ (d - 1)) * TauCeti.perimeter volume ⊤ Ω) := by rw [hper_tK]
    have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hconv.perimeter_lt_top (μ := volume) hbdd).ne))
      hvol_Ω
    rw [← measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at hreal
    have hd1 : t * t ^ (d - 1) = t ^ d := by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne d))]
    calc volume.real Ω ≤ (t * r) * (t ^ (d - 1) * (TauCeti.perimeter volume ⊤ Ω).toReal) := hreal
      _ = r * t ^ d * (TauCeti.perimeter volume ⊤ Ω).toReal := by rw [← hd1]; ring
  have htend : Tendsto (fun n : ℕ ↦
      r * (1 + (3 * R / r) * (1 / ((n : ℝ) + 3))) ^ d *
        (TauCeti.perimeter volume ⊤ Ω).toReal)
      atTop (𝓝 (r * (TauCeti.perimeter volume ⊤ Ω).toReal)) := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 3)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hpow : Tendsto (fun n : ℕ ↦ (1 + (3 * R / r) * (1 / ((n : ℝ) + 3))) ^ d)
        atTop (𝓝 1) := by
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := 3 * R / r)).mul h0)).pow d)
    simpa using ((tendsto_const_nhds (x := r)).mul hpow).mul tendsto_const_nhds
  exact ge_of_tendsto htend (Eventually.of_forall hstep)

/-- **Inradius–perimeter inequality**: for every nonempty open bounded convex set `Ω` in
`EuclideanSpace ℝ (Fin d)` (`d ≥ 1`),
`volume.real Ω ≤ inradius Ω * (TauCeti.perimeter volume ⊤ Ω).toReal`. -/
theorem volume_real_le_inradius_mul_perimeter {d : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hconv : Convex ℝ Ω) (hne : Ω.Nonempty) :
    volume.real Ω ≤ inradius Ω * (TauCeti.perimeter volume ⊤ Ω).toReal := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨x₀, -, hball⟩ := exists_ball_subset_inradius hopen hne hbdd
  let Ω₀ : Set E := (-x₀) +ᵥ Ω
  have hΩ₀_open : IsOpen Ω₀ := hopen.vadd (-x₀)
  have hΩ₀_conv : Convex ℝ Ω₀ := hconv.vadd (-x₀)
  have hΩ₀_ball : Metric.ball (0 : E) (inradius Ω₀) ⊆ Ω₀ := by
    rw [inradius_vadd]
    intro y hy; refine ⟨x₀ + y, hball ?_, by simp⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    simpa [Metric.mem_ball, dist_zero_right] using hy
  have hvol : volume.real Ω₀ = volume.real Ω := by
    rw [measureReal_def, measureReal_def, measure_vadd]
  have hΩ₀_eq : Ω₀ = (Homeomorph.addLeft (-x₀)) '' Ω := by
    ext y; simp [Ω₀, Set.mem_vadd_set_iff_neg_vadd_mem]
  have hper : TauCeti.perimeter volume ⊤ Ω₀ = TauCeti.perimeter volume ⊤ Ω := by
    rw [hΩ₀_conv.perimeter_eq_euclideanHausdorffMeasure_frontier (hbdd.vadd (-x₀))
        (by rw [hΩ₀_open.interior_eq]
            exact ⟨(-x₀) +ᵥ hne.some, Set.vadd_mem_vadd_set hne.some_mem⟩),
      hconv.perimeter_eq_euclideanHausdorffMeasure_frontier hbdd
        (by rw [hopen.interior_eq]; exact hne),
      hΩ₀_eq, ← (Homeomorph.addLeft (-x₀)).image_frontier Ω]
    exact (isometry_add_left (-x₀)).euclideanHausdorffMeasure_image (frontier Ω)
  have hineq := volume_real_le_mul_perimeter_of_ball hΩ₀_open (hbdd.vadd (-x₀)) hΩ₀_conv
    ⟨(-x₀) +ᵥ hne.some, Set.vadd_mem_vadd_set hne.some_mem⟩ hΩ₀_ball
  rwa [hvol, inradius_vadd, hper] at hineq

/-- **Inradius–diameter volume bound**: for every nonempty open bounded convex set `Ω` in
`EuclideanSpace ℝ (Fin d)` (`d ≥ 1`),
`volume.real Ω ≤ inradius Ω * (d : ℝ) * volume.real (Metric.ball 0 1) * Metric.diam Ω ^ (d - 1)`.
-/
theorem volume_real_le_inradius_mul_diam_rpow {d : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hconv : Convex ℝ Ω) (hne : Ω.Nonempty) :
    volume.real Ω ≤
      inradius Ω * (d : ℝ) *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        Metric.diam Ω ^ (d - 1) := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨x₀, hx₀⟩ := hne
  have hdiam_pos : 0 < Metric.diam Ω := by
    have := inradius_pos_of_isOpen hopen ⟨x₀, hx₀⟩ hbdd; linarith [two_mul_inradius_le_diam hbdd]
  have hper_le :
      TauCeti.perimeter volume ⊤ Ω ≤
        TauCeti.perimeter volume ⊤ (Metric.closedBall x₀ (Metric.diam Ω)) :=
    hconv.perimeter_le_of_subset
      (fun _ hy ↦ Metric.mem_closedBall.mpr (Metric.dist_le_diam_of_mem hbdd hy hx₀))
      measurableSet_closedBall.nullMeasurableSet measure_closedBall_lt_top.ne
  rw [TauCeti.perimeter_closedBall hdiam_pos, finrank_euclideanSpace_fin] at hper_le
  have hper_real := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top d) ENNReal.ofReal_ne_top)
      measure_ball_lt_top.ne) hper_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (pow_nonneg hdiam_pos.le _), ← measureReal_def] at hper_real
  calc volume.real Ω ≤ inradius Ω * (TauCeti.perimeter volume ⊤ Ω).toReal :=
        volume_real_le_inradius_mul_perimeter hopen hbdd hconv ⟨x₀, hx₀⟩
    _ ≤ inradius Ω * ((d : ℝ) * Metric.diam Ω ^ (d - 1) * volume.real (Metric.ball (0 : E) 1)) :=
        mul_le_mul_of_nonneg_left hper_real (inradius_nonneg Ω)
    _ = inradius Ω * (d : ℝ) * volume.real (Metric.ball (0 : E) 1) * Metric.diam Ω ^ (d - 1) := by
        ring

end InradiusPerimeterBounds

/-! ### 5. Slab Width Bound and Planar Inradius–Diameter Triangle Inequality -/

section SlabWidthAndPlanarArea

private lemma closedBall_subset_of_innerSupportFun {d : ℕ}
    (KB : ConvexBody (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hle : ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 → ⟪x₀, u⟫_ℝ + ρ ≤ KB.innerSupportFun u) :
    Metric.closedBall x₀ ρ ⊆ (KB : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [← ConvexBody.coe_closedBall x₀ _ hρ, ConvexBody.coe_subset_iff_forall_supportFun_le]
  intro f; rw [ConvexBody.supportFun_closedBall]
  let w : EuclideanSpace ℝ (Fin d) := (InnerProductSpace.toDual ℝ _).symm f
  have hnw_eq : ‖w‖ = ‖f‖ := (InnerProductSpace.toDual ℝ _).symm.norm_map f
  by_cases hw : w = 0
  · have hf0 : f = 0 := by
      ext y
      rw [← toDual_symm_inner f y,
        show (InnerProductSpace.toDual ℝ _).symm f = 0 from hw, inner_zero_right]; rfl
    simp [hf0, ConvexBody.supportFun_zero_right]
  · have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let u := ‖w‖⁻¹ • w
    have hu : ‖u‖ = 1 := norm_inv_smul_norm hw
    have hwu : w = ‖w‖ • u := by simp only [u, smul_smul, mul_inv_cancel₀ hnw.ne', one_smul]
    calc f x₀ + ρ * ‖f‖ = ⟪x₀, ‖w‖ • u⟫_ℝ + ρ * ‖w‖ := by
          rw [← toDual_symm_inner f x₀, ← hwu, hnw_eq]
      _ = ‖w‖ * (⟪x₀, u⟫_ℝ + ρ) := by rw [real_inner_smul_right]; ring
      _ ≤ ‖w‖ * KB.innerSupportFun u := mul_le_mul_of_nonneg_left (hle u hu) hnw.le
      _ = KB.innerSupportFun w := (KB.innerSupportFun_smul_of_nonneg u hnw.le).symm.trans
            (by rw [← hwu])
      _ = KB.supportFun f := by
          rw [KB.innerSupportFun_eq_supportFun_toDual, LinearIsometryEquiv.apply_symm_apply]

/-- **Steinhagen-type slab width bound**: every nonempty open bounded convex set `Ω` in
`EuclideanSpace ℝ (Fin d)` (`d ≥ 1`) lies between two parallel hyperplanes separated by
distance at most `(d + 1) * inradius Ω`. -/
theorem exists_slab_width_le_finrank_succ_mul_inradius {d : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hconv : Convex ℝ Ω) (hne : Ω.Nonempty) :
    ∃ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 ∧
      ∃ a : ℝ, ∀ x ∈ Ω, a ≤ ⟪x, u⟫_ℝ ∧ ⟪x, u⟫_ℝ ≤ a + ((d : ℝ) + 1) * inradius Ω := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨x₀, -, hball⟩ := exists_ball_subset_inradius hopen hne hbdd
  let Ω₀ : Set E := (-x₀) +ᵥ Ω
  have hΩ₀_open : IsOpen Ω₀ := hopen.vadd (-x₀)
  have hΩ₀_bdd : Bornology.IsBounded Ω₀ := hbdd.vadd (-x₀)
  have hΩ₀_conv : Convex ℝ Ω₀ := hconv.vadd (-x₀)
  have hΩ₀_ne : Ω₀.Nonempty := ⟨(-x₀) +ᵥ hne.some, Set.vadd_mem_vadd_set hne.some_mem⟩
  set r : ℝ := inradius Ω
  have hr_pos : 0 < r := inradius_pos_of_isOpen hopen hne hbdd
  have hinr₀ : inradius Ω₀ = r := inradius_vadd (-x₀) Ω
  have hball₀ : Metric.closedBall (0 : E) r ⊆ closure Ω₀ := by
    rw [← closure_ball (0 : E) hr_pos.ne']
    exact closure_mono fun y hy ↦ ⟨x₀ + y, hball (by simpa [dist_eq_norm] using hy), by simp⟩
  let KB : ConvexBody E :=
    ⟨closure Ω₀, hΩ₀_conv.closure, hΩ₀_bdd.isCompact_closure, hΩ₀_ne.closure⟩
  let h : E → ℝ := KB.innerSupportFun
  have hh_ge : ∀ u : E, ‖u‖ = 1 → r ≤ h u := fun _ hu ↦
    inner_unit_le_innerSupportFun KB hr_pos hball₀ hu
  have hh_cont : Continuous h := by
    let L : ℝ≥0 := ⟨sSup ((‖·‖) '' (KB : Set E)), KB.sSup_norm_image_nonneg⟩
    refine (LipschitzWith.of_dist_le_mul (K := L) fun u v ↦ ?_).continuous
    dsimp only [h]
    rw [show (L : ℝ) = sSup ((‖·‖) '' (KB : Set E)) from rfl, Real.dist_eq,
      KB.innerSupportFun_eq_supportFun_toDual u, KB.innerSupportFun_eq_supportFun_toDual v,
      dist_eq_norm, ← (InnerProductSpace.toDual ℝ E).norm_map (u - v), map_sub]
    exact KB.abs_supportFun_sub_le _ _
  let C : Set E := Metric.sphere (0 : E) 1 ∩ {u | h u = r}
  have h0_mem : (0 : E) ∈ convexHull ℝ C := by
    by_contra h0_nmem
    have hcontra (c : E) {ρ : ℝ} (hρ : r < ρ)
        (hle : ∀ u : E, ‖u‖ = 1 → ⟪c, u⟫_ℝ + ρ ≤ h u) : False := by
      have hint : Metric.ball c ρ ⊆ Ω₀ := by
        rw [← interior_closedBall c (hr_pos.trans hρ).ne',
          ← interior_closure_eq_of_isOpen_convex hΩ₀_open hΩ₀_conv]
        exact interior_mono
          (closedBall_subset_of_innerSupportFun KB c (hr_pos.le.trans hρ.le) hle)
      have hr_le : ρ ≤ r := by
        rw [← hinr₀, inradius_def]
        exact le_csSup (bddAbove_inradius hΩ₀_bdd)
          ⟨hr_pos.trans hρ, c, hint (Metric.mem_ball_self (hr_pos.trans hρ)), hint⟩
      linarith
    rcases C.eq_empty_or_nonempty with hCe | hCne
    · have hSne : (Metric.sphere (0 : E) 1).Nonempty := ⟨EuclideanSpace.single 0 (1 : ℝ), by
        rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]; simp⟩
      obtain ⟨u₀, hu₀, hmin⟩ :=
        (isCompact_sphere (0 : E) 1).exists_isMinOn hSne hh_cont.continuousOn
      have hru₀ : r < h u₀ := lt_of_le_of_ne
        (hh_ge u₀ (by rwa [Metric.mem_sphere, dist_zero_right] at hu₀))
        fun heq ↦ by have : u₀ ∈ C := ⟨hu₀, heq.symm⟩; simp [hCe] at this
      exact hcontra 0 (by linarith) fun u hu ↦ by
        rw [inner_zero_left, zero_add]
        exact le_trans (by linarith)
          (hmin (Metric.mem_sphere.mpr (by rw [dist_zero_right]; exact hu)))
    · have hC_comp : IsCompact C :=
        (isCompact_sphere (0 : E) 1).inter_right (isClosed_eq hh_cont continuous_const)
      obtain ⟨f, c, hf0, hfC⟩ := geometric_hahn_banach_point_closed
        (convex_convexHull ℝ C) hC_comp.convexHull.isClosed h0_nmem
      let w : E := (InnerProductSpace.toDual ℝ E).symm f
      have hc0 : 0 < c := by rwa [map_zero] at hf0
      have hw_ne : w ≠ 0 := fun hw0 ↦ by
        obtain ⟨u₀, hu₀⟩ := hCne; have hlt := hfC u₀ (subset_convexHull ℝ C hu₀)
        rw [← toDual_symm_inner f u₀, show (InnerProductSpace.toDual ℝ E).symm f = 0 from hw0,
          inner_zero_right] at hlt
        linarith
      have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
      let v : E := -(‖w‖⁻¹ • w)
      have hv : ‖v‖ = 1 := by simpa [v, norm_neg] using norm_inv_smul_norm hw_ne
      set δ : ℝ := ‖w‖⁻¹ * c
      have hδ : 0 < δ := mul_pos (inv_pos.mpr hnw) hc0
      have hvC : ∀ u ∈ C, ⟪u, v⟫_ℝ < -δ := fun u hu ↦ by
        have h1 := mul_lt_mul_of_pos_left (hfC u (subset_convexHull ℝ C hu)) (inv_pos.mpr hnw)
        rw [← toDual_symm_inner f u] at h1
        have h2 : ‖w‖⁻¹ * ⟪u, w⟫_ℝ = -⟪u, v⟫_ℝ := by
          simp [v, inner_neg_right, real_inner_smul_right]
        linarith
      let S₁ : Set E := Metric.sphere (0 : E) 1 ∩ {u | -δ / 2 ≤ ⟪u, v⟫_ℝ}
      have hm_ex : ∃ m : ℝ, r < m ∧ ∀ u ∈ S₁, m ≤ h u := by
        rcases S₁.eq_empty_or_nonempty with hS₁e | hS₁ne
        · exact ⟨r + 1, by linarith, fun u hu ↦ by simp [hS₁e] at hu⟩
        · have hS₁_comp : IsCompact S₁ := (isCompact_sphere (0 : E) 1).inter_right
            (isClosed_le continuous_const (continuous_id.inner continuous_const))
          obtain ⟨u₀, hu₀, hmin⟩ := hS₁_comp.exists_isMinOn hS₁ne hh_cont.continuousOn
          have hu₀_n : ‖u₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu₀.1
          have hu₀_ge : -δ / 2 ≤ ⟪u₀, v⟫_ℝ := hu₀.2
          refine ⟨h u₀, lt_of_le_of_ne (hh_ge u₀ hu₀_n) fun heq ↦ ?_, fun _ hu ↦ hmin hu⟩
          have := hvC u₀ ⟨hu₀.1, heq.symm⟩; linarith
      obtain ⟨m, hrm, hmS₁⟩ := hm_ex
      set ε : ℝ := (m - r) / 4
      set η : ℝ := min ((m - r) / 4) (ε * δ / 2)
      have hε : 0 < ε := by simp only [ε]; linarith
      have hη : 0 < η := lt_min (by linarith) (by positivity)
      refine hcontra (ε • v) (lt_add_of_pos_right r hη) fun u hu ↦ ?_
      by_cases huS₁ : u ∈ S₁
      · have hle1 : ⟪ε • v, u⟫_ℝ ≤ ε := (real_inner_le_norm _ _).trans <| by
          rw [norm_smul, Real.norm_of_nonneg hε.le, hv, hu, mul_one, mul_one]
        have hη1 : η ≤ (m - r) / 4 := min_le_left _ _
        have hmr : m ≤ h u := hmS₁ u huS₁
        simp only [ε] at hle1; linarith
      · have huS : u ∈ Metric.sphere (0 : E) 1 := by
          rw [Metric.mem_sphere, dist_zero_right]; exact hu
        have huv : ⟪u, v⟫_ℝ < -δ / 2 := by by_contra! hle; exact huS₁ ⟨huS, hle⟩
        have hle2 : ⟪ε • v, u⟫_ℝ ≤ -ε * (δ / 2) := by
          rw [real_inner_smul_left, real_inner_comm]; nlinarith
        have hη2 : η ≤ ε * δ / 2 := min_le_right _ _
        linarith [hh_ge u hu]
  obtain ⟨ι, _, z, w, hz_sub, hli, hw_pos, hw_sum, hwz⟩ :=
    eq_pos_convex_span_of_mem_convexHull h0_mem
  have hι_ne : Nonempty ι := not_isEmpty_iff.mp fun _ ↦ by simp at hw_sum
  have hcard : Fintype.card ι ≤ d + 1 := (hli.card_le_finrank_succ).trans
    (Nat.add_le_add_right ((Submodule.finrank_le _).trans finrank_euclideanSpace_fin.le) 1)
  have hi₀ : ∃ i₀ : ι, ((d : ℝ) + 1)⁻¹ ≤ w i₀ := by
    by_contra! hlt
    have hsum_lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hlt i
    rw [hw_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_lt
    have hle1 : (Fintype.card ι : ℝ) * ((d : ℝ) + 1)⁻¹ ≤ ((d : ℝ) + 1) * ((d : ℝ) + 1)⁻¹ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    rw [mul_inv_cancel₀ (by positivity)] at hle1; linarith
  obtain ⟨i₀, hi₀⟩ := hi₀
  have hzC : ∀ i : ι, z i ∈ C := fun i ↦ hz_sub (Set.mem_range_self i)
  refine ⟨z i₀, by simpa [Metric.mem_sphere, dist_zero_right] using (hzC i₀).1,
    ⟨⟪x₀, z i₀⟫_ℝ - (d : ℝ) * r, fun x hx ↦ ?_⟩⟩
  let y : E := (-x₀) +ᵥ x
  have hyz : ∀ i : ι, ⟪y, z i⟫_ℝ ≤ r := fun i ↦
    (KB.inner_le_innerSupportFun (z i) (subset_closure ⟨x, hx, rfl⟩)).trans_eq (hzC i).2
  have hsum0 : ∑ i : ι, w i * ⟪y, z i⟫_ℝ = 0 := by
    simp_rw [← real_inner_smul_right, ← inner_sum, hwz, inner_zero_right]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hsum0
  have herase : ∑ i ∈ Finset.univ.erase i₀, w i * ⟪y, z i⟫_ℝ ≤ (1 - w i₀) * r :=
    (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hyz i) (hw_pos i).le).trans_eq <| by
      rw [← Finset.sum_mul, Finset.sum_erase_eq_sub (Finset.mem_univ i₀), hw_sum]
  have hmul_low : w i₀ * (-((d : ℝ) * r)) ≤ w i₀ * ⟪y, z i₀⟫_ℝ := by
    have h1 : r * (1 - ((d : ℝ) + 1) * w i₀) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr_pos.le
      (sub_nonpos.mpr ((inv_le_iff_one_le_mul₀' (by positivity)).mp hi₀))
    linarith [show w i₀ * (-((d : ℝ) * r)) + (1 - w i₀) * r = r * (1 - ((d : ℝ) + 1) * w i₀)
      by ring]
  have hy_low : -((d : ℝ) * r) ≤ ⟪y, z i₀⟫_ℝ := le_of_mul_le_mul_left hmul_low (hw_pos i₀)
  have hy_eq : ⟪y, z i₀⟫_ℝ = ⟪x, z i₀⟫_ℝ - ⟪x₀, z i₀⟫_ℝ := by
    simp only [y, vadd_eq_add, inner_add_left, inner_neg_left]; ring
  constructor <;> linarith [hyz i₀]

/-- **Planar inradius–diameter triangle bound**: for every nonempty open bounded convex set `Ω` in
`EuclideanSpace ℝ (Fin 2)`, `inradius Ω * Metric.diam Ω / 2 ≤ volume.real Ω`. -/
theorem inradius_mul_diam_div_two_le_volume_real_finTwo
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hconv : Convex ℝ Ω) (hne : Ω.Nonempty) :
    inradius Ω * Metric.diam Ω / 2 ≤ volume.real Ω := by
  let E := EuclideanSpace ℝ (Fin 2)
  set r : ℝ := inradius Ω
  set D : ℝ := Metric.diam Ω
  have hr_pos : 0 < r := inradius_pos_of_isOpen hopen hne hbdd
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) (two_mul_inradius_le_diam hbdd)
  let K : Set E := closure Ω
  have hK_comp : IsCompact K := hbdd.isCompact_closure
  obtain ⟨⟨p₁, p₂⟩, hp₁₂, hmax⟩ := (hK_comp.prod hK_comp).exists_isMaxOn
    (hne.closure.prod hne.closure) (continuous_dist (α := E)).continuousOn
  have hdist_eq : dist p₁ p₂ = D := le_antisymm
    ((Metric.dist_le_diam_of_mem hK_comp.isBounded hp₁₂.1 hp₁₂.2).trans_eq
      (Metric.diam_closure Ω))
    ((Metric.diam_closure Ω).symm.trans_le <|
      Metric.diam_le_of_forall_dist_le (s := K) dist_nonneg fun x hx y hy ↦
        hmax (a := (x, y)) ⟨hx, hy⟩)
  let e : E := D⁻¹ • (p₂ - p₁)
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hD_pos.le), ← dist_eq_norm p₂ p₁,
      dist_comm, hdist_eq, inv_mul_cancel₀ hD_pos.ne']
  let u : E := WithLp.toLp 2 ![-e 1, e 0]
  have hu0 : u 0 = -e 1 := rfl
  have hu1 : u 1 = e 0 := rfl
  have hu_norm : ‖u‖ = 1 := by
    have he2 : e 0 ^ 2 + e 1 ^ 2 = 1 := by
      have hsq := congrArg (· ^ 2) he_norm
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Fin.sum_univ_two, one_pow] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, hu0, hu1]
    simp [Real.norm_eq_abs, sq_abs, add_comm, he2]
  obtain ⟨x₀, -, hball⟩ := exists_ball_subset_inradius hopen hne hbdd
  have hq_mem (s : ℝ) (hs : |s| ≤ r) : x₀ + s • u ∈ K := by
    have hball_K : Metric.closedBall x₀ r ⊆ K :=
      (closure_ball x₀ hr_pos.ne').symm ▸ closure_mono hball
    exact hball_K <| by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hu_norm, mul_one,
        Real.norm_eq_abs]; exact hs
  let p₃ : E := if 0 ≤ ⟪x₀ - p₁, u⟫_ℝ then x₀ + r • u else x₀ + (-r) • u
  have hp₃_K : p₃ ∈ K := by
    dsimp only [p₃]; split_ifs
    · exact hq_mem r (abs_of_pos hr_pos).le
    · exact hq_mem (-r) (by rw [abs_neg, abs_of_pos hr_pos])
  have hr_le : r ≤ |⟪p₃ - p₁, u⟫_ℝ| := by
    have hadd (s : ℝ) : ⟪(x₀ + s • u) - p₁, u⟫_ℝ = ⟪x₀ - p₁, u⟫_ℝ + s := by
      rw [add_sub_right_comm, inner_add_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
    dsimp only [p₃]; split_ifs with h0
    · rw [hadd, abs_of_nonneg (by linarith)]; linarith
    · push Not at h0; rw [hadd, abs_of_neg (by linarith)]; linarith
  have hdet : (p₂ 0 - p₁ 0) * (p₃ 1 - p₁ 1) - (p₃ 0 - p₁ 0) * (p₂ 1 - p₁ 1) =
      D * ⟪p₃ - p₁, u⟫_ℝ := by
    have hp21 : p₂ - p₁ = D • e := (smul_inv_smul₀ hD_pos.ne' (p₂ - p₁)).symm
    have hp₂₀ : p₂ 0 - p₁ 0 = D * e 0 := congrArg (fun z : E ↦ z 0) hp21
    have hp₂₁ : p₂ 1 - p₁ 1 = D * e 1 := congrArg (fun z : E ↦ z 1) hp21
    rw [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, RCLike.inner_apply,
      conj_trivial, conj_trivial]
    change _ = D * (u 0 * (p₃ 0 - p₁ 0) + u 1 * (p₃ 1 - p₁ 1))
    rw [hu0, hu1, hp₂₀, hp₂₁]; ring
  have htri_sub : convexHull ℝ ({p₁, p₂, p₃} : Set E) ⊆ K :=
    hconv.closure.convexHull_subset_iff.mpr fun q hq ↦ by
      rcases hq with rfl | rfl | rfl <;> first | exact hp₁₂.1 | exact hp₁₂.2 | exact hp₃_K
  have hvol_K : volume.real K = volume.real Ω := by
    have hsub : K \ Ω ⊆ frontier Ω := fun _ hy ↦
      ⟨hy.1, fun hyi ↦ hy.2 (hopen.interior_eq ▸ hyi)⟩
    have hK_ae : K =ᵐ[volume] Ω := ae_eq_set.2
      ⟨measure_mono_null hsub (hconv.addHaar_frontier volume),
       by rw [Set.sdiff_eq_empty.2 subset_closure, measure_empty]⟩
    simp only [measureReal_def, measure_congr hK_ae]
  calc r * D / 2 ≤ D * |⟪p₃ - p₁, u⟫_ℝ| / 2 :=
        div_le_div_of_nonneg_right
          (by rw [mul_comm r D]; exact mul_le_mul_of_nonneg_left hr_le hD_pos.le) (by positivity)
    _ = |D * ⟪p₃ - p₁, u⟫_ℝ| / 2 := by rw [abs_mul, abs_of_pos hD_pos]
    _ = |(p₂ 0 - p₁ 0) * (p₃ 1 - p₁ 1) - (p₃ 0 - p₁ 0) * (p₂ 1 - p₁ 1)| / 2 := by rw [hdet]
    _ = volume.real (convexHull ℝ ({p₁, p₂, p₃} : Set E)) :=
        (EuclideanSpace.volumeReal_convexHull_triple p₁ p₂ p₃).symm
    _ ≤ volume.real K := measureReal_mono htri_sub hK_comp.measure_lt_top.ne
    _ = volume.real Ω := hvol_K

end SlabWidthAndPlanarArea

end Convex
