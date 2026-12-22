module

public import PaperLib.Analysis.PDE.NonlocalPorousMedium.PowerNonlinearity
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Pointwise Fractional $p$-Laplacian, Weighted Tail Space, and Hyperplane Reflection Geometry

Foundational analytical and geometric infrastructure on `EuclideanSpace ℝ (Fin n)` for the
fractional $p$-Laplacian $(-\Delta)^s_p$ ($p \ge 2$, $s \in (0, 1)$) and the method of moving
planes:

1. **Hyperplane reflection geometry (`planeReflect`, `dirReflect`)**: coordinate-0 hyperplane
   reflection `x ↦ (2 λ - x₀, x')` and general unit-direction reflection
   `x ↦ x + 2 (λ - ⟪x, e⟫) e`, isometric/measurable equivalences, volume preservation, distance
   reflection identities, orthogonal rotation aligning `e₀` with any unit vector `e`, radiality
   from reflection invariance, `leftHalfSpace`, `reflectedFun`, `antisymmDiff`
   (`IsAntisymmetricAbout`), `IsSymmetricInFirstCoord`, and `IsConvexInFirstCoord`.
2. **Signed $(p - 1)$-power monotonicity (`porosityPhi (p - 1)`)**: sharp lower monotonicity
   `2 ^ (2 - p) * (a - b) ^ (p - 1) ≤ porosityPhi (p - 1) a - porosityPhi (p - 1) b` (`2 ≤ p`),
   mean-value Lipschitz bound, and nonnegative homogeneity.
3. **Weighted tail space $\mathcal{L}_{sp}$ and local $C^{1,1}$ regularity**: `MemFracPTail`
   (bounded functions, scaling, isometry invariance, exterior kernel integrability) and
   `IsLocallyC11` (differentiability, quadratic Taylor bound via MVT, scaling, isometries, $C^2$).
4. **Pointwise Cauchy principal value fractional $p$-Laplacian**: `fracPLaplacianTrunc`,
   `HasFracPLaplacianPV`, `fracPLaplacianPV`, `fracPLaplacian`, PV convergence on
   `IsLocallyC11 Ω u ∩ MemFracPTail s p u` (`0 < s < 1`, `2 ≤ p`), scaling, isometry invariance,
   vanishing on constants, and non-vacuity/sharpness witnesses.

## Main declarations

* `TauCeti.PDE.planeReflect`, `TauCeti.PDE.planeReflectIsometryEquiv`,
  `TauCeti.PDE.planeReflect_measurePreserving`, `TauCeti.PDE.norm_sub_planeReflect_sq_sub`,
  `TauCeti.PDE.inv_rpow_norm_sub_planeReflect_lt`.
* `TauCeti.PDE.dirReflect`, `TauCeti.PDE.dirReflectIsometryEquiv`,
  `TauCeti.PDE.dirReflect_measurePreserving`,
  `TauCeti.PDE.exists_linearIsometryEquiv_map_single_zero`,
  `TauCeti.PDE.eq_of_norm_eq_of_forall_dirReflect_eq`.
* `TauCeti.PDE.leftHalfSpace`, `TauCeti.PDE.reflectedFun`, `TauCeti.PDE.antisymmDiff`,
  `TauCeti.PDE.IsAntisymmetricAbout`, `TauCeti.PDE.IsConvexInFirstCoord`,
  `TauCeti.PDE.IsSymmetricInFirstCoord`, `TauCeti.PDE.planeReflect_mem_of_symmetric_convex`.
* `TauCeti.PDE.two_rpow_sub_mul_rpow_le_porosityPhi_sub`,
  `TauCeti.PDE.porosityPhi_sub_le_neg_two_rpow_mul`, `TauCeti.PDE.abs_porosityPhi_sub_le`,
  `TauCeti.PDE.porosityPhi_smul_of_nonneg`.
* `TauCeti.PDE.MemFracPTail`, `TauCeti.PDE.MemFracPTail.integrableOn_kernel_compl_ball`,
  `TauCeti.PDE.IsLocallyC11`, `TauCeti.PDE.IsLocallyC11.abs_sub_fderiv_le`.
* `TauCeti.PDE.fracPLaplacianTrunc`, `TauCeti.PDE.HasFracPLaplacianPV`,
  `TauCeti.PDE.fracPLaplacianPV`, `TauCeti.PDE.fracPLaplacian`,
  `TauCeti.PDE.hasFracPLaplacianPV_of_isLocallyC11`,
  `TauCeti.PDE.fracPLaplacian_comp_isometryEquiv`,
  `TauCeti.PDE.fracPLaplacian_smul_of_nonneg`, `TauCeti.PDE.fracPLaplacian_const`,
  `TauCeti.PDE.exists_isLocallyC11_memFracPTail_nonconst`, `TauCeti.PDE.exists_not_memFracPTail`.

## Source correspondence

Standard pointwise Cauchy principal value and moving-plane foundations for $(-\Delta)^s_p$
(Chen–Li, *Adv. Math.* 335 (2018), 735–758; Dai–Liu–Wang, *Commun. Contemp. Math.* 24 (2022)).

## References

* Pengyan Wang, *Symmetry and monotonicity of solutions to elliptic and parabolic fractional
  $p$-equations*, arXiv:2502.16158 (2025) (source licensed under CC0 1.0).
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set PaperLib.PDE
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Hyperplane Reflection Geometry, Half-Spaces, and Antisymmetry -/

section PlaneReflect

variable {n : ℕ} [NeZero n]

/-- Reflection across the coordinate-0 hyperplane `{y | y 0 = lam}`. -/
def planeReflect (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Function.update x.ofLp 0 (2 * lam - x 0))

theorem planeReflect_def (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    planeReflect lam x = WithLp.toLp 2 (Function.update x.ofLp 0 (2 * lam - x 0)) := by rfl

@[simp, grind =] theorem planeReflect_apply_zero (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    planeReflect lam x 0 = 2 * lam - x 0 := by simp [planeReflect]

@[simp, grind =] theorem planeReflect_apply_ne (lam : ℝ) (x : EuclideanSpace ℝ (Fin n))
    {i : Fin n} (hi : i ≠ 0) : planeReflect lam x i = x i := by simp [planeReflect, hi]

@[simp] theorem planeReflect_involutive (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    planeReflect lam (planeReflect lam x) = x := by ext i; by_cases hi : i = 0 <;> simp [hi]

@[simp] theorem planeReflect_eq_self_iff (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    planeReflect lam x = x ↔ x 0 = lam := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z 0) h
    rw [planeReflect_apply_zero] at h0; linarith
  · ext i; by_cases hi : i = 0
    · subst hi; rw [planeReflect_apply_zero, h]; ring
    · exact planeReflect_apply_ne lam x hi

/-- Coordinate-0 hyperplane reflection `planeReflect lam` is an isometry. -/
theorem planeReflect_isometry (lam : ℝ) : Isometry (planeReflect (n := n) lam) := by
  refine Isometry.of_dist_eq fun x y ↦ ?_
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i = 0
  · subst hi; simp only [Real.dist_eq, planeReflect_apply_zero]
    rw [show 2 * lam - x 0 - (2 * lam - y 0) = -(x 0 - y 0) by ring, abs_neg]
  · simp [Real.dist_eq, planeReflect_apply_ne lam _ hi]

/-- Coordinate-0 hyperplane reflection `planeReflect lam` is continuous. -/
theorem planeReflect_continuous (lam : ℝ) : Continuous (planeReflect (n := n) lam) :=
  (planeReflect_isometry lam).continuous

/-- Bundled isometric equivalence for `planeReflect lam`. -/
def planeReflectIsometryEquiv (lam : ℝ) :
    EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n) where
  toFun := planeReflect lam; invFun := planeReflect lam
  left_inv := planeReflect_involutive lam; right_inv := planeReflect_involutive lam
  isometry_toFun := planeReflect_isometry lam

theorem planeReflectIsometryEquiv_def (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    planeReflectIsometryEquiv lam x = planeReflect lam x := by rfl

@[simp, grind =] theorem planeReflectIsometryEquiv_apply (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : planeReflectIsometryEquiv lam x = planeReflect lam x := by
  rfl

@[simp] theorem planeReflectIsometryEquiv_symm (lam : ℝ) :
    (planeReflectIsometryEquiv (n := n) lam).symm = planeReflectIsometryEquiv lam := by rfl

/-- Bundled measurable equivalence for `planeReflect lam`. -/
def planeReflectMeasurableEquiv (lam : ℝ) :
    EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin n) :=
  (planeReflectIsometryEquiv lam).toHomeomorph.toMeasurableEquiv

theorem planeReflectMeasurableEquiv_def (lam : ℝ) :
    planeReflectMeasurableEquiv (n := n) lam =
      (planeReflectIsometryEquiv lam).toHomeomorph.toMeasurableEquiv := by rfl

@[simp, grind =] theorem planeReflectMeasurableEquiv_apply (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : planeReflectMeasurableEquiv lam x = planeReflect lam x := by
  rfl

@[simp] theorem planeReflectMeasurableEquiv_symm (lam : ℝ) :
    (planeReflectMeasurableEquiv (n := n) lam).symm = planeReflectMeasurableEquiv lam := by rfl

/-- Coordinate-0 hyperplane reflection `planeReflect lam` preserves Lebesgue volume. -/
theorem planeReflect_measurePreserving (lam : ℝ) :
    MeasurePreserving (planeReflect (n := n) lam) volume volume :=
  (planeReflectIsometryEquiv lam).toRealAffineIsometryEquiv.measurePreserving

/-- Squared-distance reflection identity
`‖x - planeReflect lam y‖ ^ 2 - ‖x - y‖ ^ 2 = 4 * (lam - x 0) * (lam - y 0)`. -/
theorem norm_sub_planeReflect_sq_sub (lam : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖x - planeReflect lam y‖ ^ 2 - ‖x - y‖ ^ 2 = 4 * (lam - x 0) * (lam - y 0) := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_sub_distrib]
  have hzero : ∀ i ∈ Finset.univ, i ≠ (0 : Fin n) →
      ‖(x - planeReflect lam y) i‖ ^ 2 - ‖(x - y) i‖ ^ 2 = 0 := fun i _ hi ↦ by
    simp [PiLp.sub_apply, planeReflect_apply_ne lam y hi]
  rw [Finset.sum_eq_single 0 hzero (by simp)]
  simp only [PiLp.sub_apply, planeReflect_apply_zero, Real.norm_eq_abs, sq_abs]; ring

/-- Two points in `{z | z 0 < lam}` are closer to each other than to the reflected point. -/
theorem norm_sub_lt_norm_sub_planeReflect {lam : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x 0 < lam) (hy : y 0 < lam) : ‖x - y‖ < ‖x - planeReflect lam y‖ := by
  have hpos : 0 < 4 * (lam - x 0) * (lam - y 0) :=
    mul_pos (mul_pos (by norm_num) (sub_pos.mpr hx)) (sub_pos.mpr hy)
  have hsq : ‖x - y‖ ^ 2 < ‖x - planeReflect lam y‖ ^ 2 := by
    linarith [norm_sub_planeReflect_sq_sub lam x y]
  nlinarith [norm_nonneg (x - y), norm_nonneg (x - planeReflect lam y)]

/-- Kernel comparison across `planeReflect lam` for `0 < α` and `x ≠ y` in `{z | z 0 < lam}`. -/
theorem inv_rpow_norm_sub_planeReflect_lt {α lam : ℝ} (hα : 0 < α)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x 0 < lam) (hy : y 0 < lam) (hxy : x ≠ y) :
    1 / ‖x - planeReflect lam y‖ ^ α < 1 / ‖x - y‖ ^ α := by
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  exact one_div_lt_one_div_of_lt (Real.rpow_pos_of_pos hpos α)
    (Real.rpow_lt_rpow hpos.le (norm_sub_lt_norm_sub_planeReflect hx hy) hα)

/-- Negative-exponent kernel comparison across `planeReflect lam` for `0 < α`. -/
theorem rpow_neg_norm_sub_planeReflect_lt {α lam : ℝ} (hα : 0 < α)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x 0 < lam) (hy : y 0 < lam) (hxy : x ≠ y) :
    ‖x - planeReflect lam y‖ ^ (-α) < ‖x - y‖ ^ (-α) := by
  rw [Real.rpow_neg (norm_nonneg _), Real.rpow_neg (norm_nonneg _), ← one_div, ← one_div]
  exact inv_rpow_norm_sub_planeReflect_lt hα hx hy hxy

/-- Strict positivity of `1 / ‖x - y‖ ^ α - 1 / ‖x - planeReflect lam y‖ ^ α`. -/
theorem sub_inv_rpow_norm_sub_planeReflect_pos {α lam : ℝ} (hα : 0 < α)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x 0 < lam) (hy : y 0 < lam) (hxy : x ≠ y) :
    0 < 1 / ‖x - y‖ ^ α - 1 / ‖x - planeReflect lam y‖ ^ α :=
  sub_pos.mpr (inv_rpow_norm_sub_planeReflect_lt hα hx hy hxy)

end PlaneReflect

section DirReflect

variable {n : ℕ}

/-- Reflection across `{z | ⟪z, e⟫_ℝ = lam}` along direction `e`. -/
def dirReflect (e : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := x + (2 * (lam - ⟪x, e⟫_ℝ)) • e

theorem dirReflect_def (e : EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : dirReflect e lam x = x + (2 * (lam - ⟪x, e⟫_ℝ)) • e := by
  rfl

/-- When `‖e‖ = 1`, `dirReflect e lam` transforms `⟪·, e⟫_ℝ` by `t ↦ 2 * lam - t`. -/
theorem inner_dirReflect {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ⟪dirReflect e lam x, e⟫_ℝ = 2 * lam - ⟪x, e⟫_ℝ := by
  rw [dirReflect, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, he]
  simp only [starRingEnd_apply, star_trivial]; ring

@[simp] theorem dirReflect_involutive {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : dirReflect e lam (dirReflect e lam x) = x := by
  rw [dirReflect, inner_dirReflect he, dirReflect, add_assoc, ← add_smul]
  rw [show 2 * (lam - ⟪x, e⟫_ℝ) + 2 * (lam - (2 * lam - ⟪x, e⟫_ℝ)) = 0 by ring, zero_smul,
    add_zero]

/-- For unit `e`, `dirReflect e lam` is an isometry. -/
theorem dirReflect_isometry {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) (lam : ℝ) :
    Isometry (dirReflect e lam) := by
  refine Isometry.of_dist_eq fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have hdiff : dirReflect e lam x - dirReflect e lam y = (x - y) - (2 * ⟪x - y, e⟫_ℝ) • e := by
    simp only [dirReflect, inner_sub_left]; module
  rw [hdiff, norm_sub_sq_real, inner_smul_right, norm_smul, he, real_inner_comm e (x - y)]
  simp only [mul_one, Real.norm_eq_abs, sq_abs]; ring

/-- Bundled isometric equivalence for `dirReflect e lam` when `‖e‖ = 1`. -/
def dirReflectIsometryEquiv {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) (lam : ℝ) :
    EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n) where
  toFun := dirReflect e lam; invFun := dirReflect e lam
  left_inv := dirReflect_involutive he lam; right_inv := dirReflect_involutive he lam
  isometry_toFun := dirReflect_isometry he lam

theorem dirReflectIsometryEquiv_def {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : dirReflectIsometryEquiv he lam x = dirReflect e lam x := by
  rfl

@[simp, grind =] theorem dirReflectIsometryEquiv_apply {e : EuclideanSpace ℝ (Fin n)}
    (he : ‖e‖ = 1) (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    dirReflectIsometryEquiv he lam x = dirReflect e lam x := by rfl

@[simp] theorem dirReflectIsometryEquiv_symm {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (lam : ℝ) : (dirReflectIsometryEquiv he lam).symm = dirReflectIsometryEquiv he lam := by rfl

/-- For unit `e`, `dirReflect e lam` preserves Lebesgue volume. -/
theorem dirReflect_measurePreserving {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) (lam : ℝ) :
    MeasurePreserving (dirReflect e lam) volume volume :=
  (dirReflectIsometryEquiv he lam).toRealAffineIsometryEquiv.measurePreserving

/-- Reflecting in direction `EuclideanSpace.single 0 1` coincides with `planeReflect`. -/
theorem dirReflect_single_zero [NeZero n] (lam : ℝ) :
    dirReflect (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) lam = planeReflect lam := by
  funext x; ext i
  rw [dirReflect, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.inner_single_right]
  simp only [starRingEnd_apply, star_trivial, one_mul, EuclideanSpace.single, PiLp.single_apply]
  by_cases hi : i = 0
  · subst hi; simp [planeReflect_apply_zero]; ring
  · simp [hi]

/-- Any linear isometry equivalence intertwines `dirReflect`. -/
theorem linearIsometryEquiv_dirReflect
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (e : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    U (dirReflect e lam x) = dirReflect (U e) lam (U x) := by
  rw [dirReflect, dirReflect, map_add, map_smul, U.inner_map_map]

/-- Any linear isometry equivalence conjugates `planeReflect` to `dirReflect (U e₀)`. -/
theorem linearIsometryEquiv_planeReflect [NeZero n]
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    U (planeReflect lam x) = dirReflect (U (EuclideanSpace.single 0 1)) lam (U x) := by
  rw [← dirReflect_single_zero lam, linearIsometryEquiv_dirReflect]

/-- For every unit vector `e : EuclideanSpace ℝ (Fin n)` (`n ≥ 1`), there exists a linear
isometry equivalence sending `EuclideanSpace.single 0 1` to `e`. -/
theorem exists_linearIsometryEquiv_map_single_zero [NeZero n]
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    ∃ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      U (EuclideanSpace.single 0 1) = e := by
  let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1
  have he0 : ‖e0‖ = 1 := by simp [e0, EuclideanSpace.single, PiLp.norm_single]
  exact ⟨(ℝ ∙ (e0 - e))ᗮ.reflection, Submodule.reflection_sub (he0.trans he.symm)⟩

/-- A function invariant under all hyperplane reflections through `0` is radial. -/
theorem eq_of_norm_eq_of_forall_dirReflect_eq {α : Type*} {f : EuclideanSpace ℝ (Fin n) → α}
    {x y : EuclideanSpace ℝ (Fin n)}
    (h : ∀ e : EuclideanSpace ℝ (Fin n), ‖e‖ = 1 → f (dirReflect e 0 x) = f x)
    (hnorm : ‖x‖ = ‖y‖) : f x = f y := by
  by_cases hxy : x = y
  · subst hxy; rfl
  let e : EuclideanSpace ℝ (Fin n) := ‖x - y‖⁻¹ • (x - y)
  have hne : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  have he : ‖e‖ = 1 := by
    simp only [e, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ hne
  have hinner : 2 * ⟪x, x - y⟫_ℝ = ‖x - y‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, hnorm]; ring
  have hid : dirReflect e 0 x = y := by
    dsimp only [e]; rw [dirReflect, zero_sub, mul_neg, neg_smul, inner_smul_right, smul_smul,
      show 2 * (‖x - y‖⁻¹ * ⟪x, x - y⟫_ℝ) * ‖x - y‖⁻¹ = (2 * ⟪x, x - y⟫_ℝ) / ‖x - y‖ ^ 2 by ring,
      hinner, div_self (pow_ne_zero 2 hne), one_smul]; abel
  exact (h e he).symm.trans (congrArg f hid)

end DirReflect

section HalfSpaceAndSymmetry

variable {n : ℕ} [NeZero n]

/-- Open left half-space `{x | x 0 < lam}` in `EuclideanSpace ℝ (Fin n)`. -/
def leftHalfSpace (lam : ℝ) : Set (EuclideanSpace ℝ (Fin n)) := {x | x 0 < lam}

theorem leftHalfSpace_def (lam : ℝ) : leftHalfSpace (n := n) lam = {x | x 0 < lam} := by rfl

@[simp, grind =] theorem mem_leftHalfSpace_iff {lam : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ leftHalfSpace lam ↔ x 0 < lam := Iff.rfl

theorem isOpen_leftHalfSpace (lam : ℝ) : IsOpen (leftHalfSpace (n := n) lam) :=
  isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) 0) continuous_const

theorem measurableSet_leftHalfSpace (lam : ℝ) : MeasurableSet (leftHalfSpace (n := n) lam) :=
  (isOpen_leftHalfSpace lam).measurableSet

theorem planeReflect_mem_leftHalfSpace_iff (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : planeReflect lam x ∈ leftHalfSpace lam ↔ lam < x 0 := by
  rw [mem_leftHalfSpace_iff, planeReflect_apply_zero]; constructor <;> intro h <;> linarith

/-- Function `x ↦ u (planeReflect lam x)` reflected across `{z | z 0 = lam}`. -/
def reflectedFun (lam : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := u (planeReflect lam x)

theorem reflectedFun_def (lam : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : reflectedFun lam u x = u (planeReflect lam x) := by rfl

@[simp, grind =] theorem reflectedFun_apply (lam : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : reflectedFun lam u x = u (planeReflect lam x) := by rfl

theorem reflectedFun_planeReflect (lam : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : reflectedFun lam u (planeReflect lam x) = u x := by
  rw [reflectedFun_apply, planeReflect_involutive]

/-- Antisymmetric comparison difference `w_λ(x) = u(x^λ) - u(x)`. -/
def antisymmDiff (lam : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := u (planeReflect lam x) - u x

theorem antisymmDiff_def (lam : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : antisymmDiff lam u x = u (planeReflect lam x) - u x := by
  rfl

@[simp, grind =] theorem antisymmDiff_apply (lam : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : antisymmDiff lam u x = u (planeReflect lam x) - u x := by
  rfl

theorem antisymmDiff_planeReflect (lam : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    antisymmDiff lam u (planeReflect lam x) = -antisymmDiff lam u x := by
  simp only [antisymmDiff_apply, planeReflect_involutive]; ring

/-- On `{x | x 0 = lam}`, `antisymmDiff lam u` vanishes. -/
theorem antisymmDiff_eq_zero_of_apply_zero {lam : ℝ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x 0 = lam) : antisymmDiff lam u x = 0 := by
  rw [antisymmDiff_apply, (planeReflect_eq_self_iff lam x).mpr hx, sub_self]

/-- Predicate `w (planeReflect lam x) = -w x` for all `x`. -/
def IsAntisymmetricAbout (lam : ℝ) (w : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x, w (planeReflect lam x) = -w x

theorem isAntisymmetricAbout_def (lam : ℝ) (w : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsAntisymmetricAbout lam w ↔ ∀ x, w (planeReflect lam x) = -w x := Iff.rfl

@[simp, grind =] theorem isAntisymmetricAbout_iff {lam : ℝ} {w : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsAntisymmetricAbout lam w ↔ ∀ x, w (planeReflect lam x) = -w x := Iff.rfl

/-- `antisymmDiff lam u` is antisymmetric about `{x | x 0 = lam}`. -/
theorem isAntisymmetricAbout_antisymmDiff (lam : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsAntisymmetricAbout lam (antisymmDiff lam u) := antisymmDiff_planeReflect lam u

/-- A set `Ω` is convex in the first coordinate if segments sharing coordinates `i ≠ 0` lie in `Ω`.
-/
def IsConvexInFirstCoord (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x ∈ Ω, ∀ y ∈ Ω, (∀ i ≠ 0, x i = y i) →
    ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • x + t • y ∈ Ω

theorem isConvexInFirstCoord_def (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsConvexInFirstCoord Ω ↔ ∀ x ∈ Ω, ∀ y ∈ Ω, (∀ i ≠ 0, x i = y i) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • x + t • y ∈ Ω := Iff.rfl

@[simp, grind =] theorem isConvexInFirstCoord_iff {Ω : Set (EuclideanSpace ℝ (Fin n))} :
    IsConvexInFirstCoord Ω ↔ ∀ x ∈ Ω, ∀ y ∈ Ω, (∀ i ≠ 0, x i = y i) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • x + t • y ∈ Ω := Iff.rfl

/-- Every convex set is convex in the first coordinate. -/
theorem IsConvexInFirstCoord.of_convex {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : Convex ℝ Ω) :
    IsConvexInFirstCoord Ω := fun _ hx _ hy _ t ht ↦
  hΩ hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

/-- A set `Ω` is symmetric in the first coordinate if `planeReflect 0` maps `Ω` into `Ω`. -/
def IsSymmetricInFirstCoord (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x ∈ Ω, planeReflect 0 x ∈ Ω

theorem isSymmetricInFirstCoord_def (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsSymmetricInFirstCoord Ω ↔ ∀ x ∈ Ω, planeReflect 0 x ∈ Ω := Iff.rfl

@[simp, grind =] theorem isSymmetricInFirstCoord_iff {Ω : Set (EuclideanSpace ℝ (Fin n))} :
    IsSymmetricInFirstCoord Ω ↔ ∀ x ∈ Ω, planeReflect 0 x ∈ Ω := Iff.rfl

/-- If `Ω` is symmetric and convex in the first coordinate and `lam ≤ 0`, then for `x ∈ Ω`
with `x 0 < lam`, `planeReflect lam x` and the joining segment lie in `Ω`. -/
theorem planeReflect_mem_of_symmetric_convex {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hsym : IsSymmetricInFirstCoord Ω) (hconv : IsConvexInFirstCoord Ω) {lam : ℝ} (hlam : lam ≤ 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (hx0 : x 0 < lam) :
    planeReflect lam x ∈ Ω ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • x + t • planeReflect lam x ∈ Ω := by
  have hxneg : x 0 < 0 := hx0.trans_le hlam
  let y : EuclideanSpace ℝ (Fin n) := planeReflect 0 x
  have hy : y ∈ Ω := hsym x hx
  have hy_eq : ∀ i ≠ 0, x i = y i := fun i hi ↦ (planeReflect_apply_ne 0 x hi).symm
  let t₀ : ℝ := 1 - lam / x 0
  have ht₀_mem : t₀ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [(div_lt_iff_of_neg hxneg).mpr (by linarith : 1 * x 0 < lam)],
      by linarith [div_nonneg_of_nonpos hlam hxneg.le]⟩
  have hcomb : (1 - t₀) • x + t₀ • y = planeReflect lam x := by
    ext i; rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    by_cases hi : i = 0
    · subst hi; simp only [y, planeReflect_apply_zero, mul_zero, zero_sub]
      dsimp only [t₀]; field_simp [hxneg.ne]; ring
    · rw [planeReflect_apply_ne lam x hi, ← hy_eq i hi]; ring
  have hrefl : planeReflect lam x ∈ Ω := hcomb ▸ hconv x hx y hy hy_eq t₀ ht₀_mem
  exact ⟨hrefl, fun t ht ↦ hconv x hx _ hrefl (fun i hi ↦ (planeReflect_apply_ne lam x hi).symm)
    t ht⟩

end HalfSpaceAndSymmetry

/-! ### 2. Signed $(p - 1)$-Power Monotonicity and Homogeneity ($p \ge 2$) -/

section SignedPowerBounds

private lemma rpow_add_le_add_rpow_of_one_le {m u v : ℝ} (hm : 1 ≤ m) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u ^ m + v ^ m ≤ (u + v) ^ m := by
  by_cases huv : u + v = 0
  · simp [show u = 0 by linarith, show v = 0 by linarith, Real.zero_rpow (by linarith : m ≠ 0)]
  have hpos : 0 < u + v := lt_of_le_of_ne (add_nonneg hu hv) (Ne.symm huv)
  have hterm : ∀ {w : ℝ}, 0 ≤ w → w ≤ u + v → (w / (u + v)) ^ m ≤ w / (u + v) := by
    intro w hw hle; rcases hw.eq_or_lt with rfl | hwpos
    · simp [Real.zero_rpow (by linarith : m ≠ 0)]
    · simpa using Real.rpow_le_rpow_of_exponent_ge (div_pos hwpos hpos)
        ((div_le_one hpos).mpr hle) hm
  have hsum : (u ^ m + v ^ m) / (u + v) ^ m ≤ 1 := by
    calc (u ^ m + v ^ m) / (u + v) ^ m = (u / (u + v)) ^ m + (v / (u + v)) ^ m := by
          rw [Real.div_rpow hu hpos.le, Real.div_rpow hv hpos.le, add_div]
      _ ≤ u / (u + v) + v / (u + v) :=
          add_le_add (hterm hu (le_add_of_nonneg_right hv)) (hterm hv (le_add_of_nonneg_left hu))
      _ = 1 := by field_simp
  exact (div_le_one (Real.rpow_pos_of_pos hpos m)).mp hsum

/-- Lower algebraic monotonicity for `porosityPhi (p - 1)` (`2 ≤ p`):
`2 ^ (2 - p) * (a - b) ^ (p - 1) ≤ porosityPhi (p - 1) a - porosityPhi (p - 1) b` for `b ≤ a`.
-/
theorem two_rpow_sub_mul_rpow_le_porosityPhi_sub {p a b : ℝ} (hp : 2 ≤ p) (hab : b ≤ a) :
    (2 : ℝ) ^ (2 - p) * (a - b) ^ (p - 1) ≤ porosityPhi (p - 1) a - porosityPhi (p - 1) b := by
  have hm : 1 ≤ p - 1 := by linarith
  have hm_pos : 0 < p - 1 := by linarith
  have h2_le : (2 : ℝ) ^ (2 - p) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
  have hnonneg : ∀ {u v : ℝ}, 0 ≤ v → v ≤ u →
      (2 : ℝ) ^ (2 - p) * (u - v) ^ (p - 1) ≤ porosityPhi (p - 1) u - porosityPhi (p - 1) v := by
    intro u v hv hvu
    rw [porosityPhi_eq_rpow_of_nonneg hm_pos (hv.trans hvu),
      porosityPhi_eq_rpow_of_nonneg hm_pos hv]
    have hsub := rpow_add_le_add_rpow_of_one_le hm (sub_nonneg.mpr hvu) hv
    rw [sub_add_cancel] at hsub
    exact (mul_le_of_le_one_left (Real.rpow_nonneg (sub_nonneg.mpr hvu) _) h2_le).trans
      (by linarith)
  rcases le_total 0 b with hb | hb
  · exact hnonneg hb hab
  rcases le_total a 0 with ha | ha
  · have h := hnonneg (neg_nonneg.mpr ha) (neg_le_neg hab)
    rw [porosityPhi_neg, porosityPhi_neg, show -b - -a = a - b by ring] at h; linarith
  · rw [porosityPhi_eq_rpow_of_nonneg hm_pos ha, porosityPhi_eq_neg_rpow_of_nonpos hm_pos hb,
      sub_neg_eq_add]
    have hconv := (convexOn_rpow hm).2 (show a ∈ Ici (0 : ℝ) from ha)
      (show -b ∈ Ici (0 : ℝ) from neg_nonneg.mpr hb)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hconv
    rw [show 1 / 2 * a + 1 / 2 * (-b) = (a - b) / 2 by ring,
      Real.div_rpow (sub_nonneg.mpr hab) zero_le_two] at hconv
    have h2p : (2 : ℝ) / (2 : ℝ) ^ (p - 1) = (2 : ℝ) ^ (2 - p) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg zero_le_two,
        show (2 : ℝ) * (2 : ℝ) ^ (-(p - 1)) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(p - 1)) by
          rw [Real.rpow_one], ← Real.rpow_add two_pos]
      congr 1; ring
    nlinarith [show (2 : ℝ) ^ (2 - p) * (a - b) ^ (p - 1) =
        2 * ((a - b) ^ (p - 1) / (2 : ℝ) ^ (p - 1)) by rw [← h2p]; ring]

/-- Reversed lower algebraic monotonicity for `porosityPhi (p - 1)` when `2 ≤ p` and `a ≤ b`. -/
theorem porosityPhi_sub_le_neg_two_rpow_mul {p a b : ℝ} (hp : 2 ≤ p) (hab : a ≤ b) :
    porosityPhi (p - 1) a - porosityPhi (p - 1) b ≤ -((2 : ℝ) ^ (2 - p) * (b - a) ^ (p - 1)) := by
  linarith [two_rpow_sub_mul_rpow_le_porosityPhi_sub hp hab]

/-- Mean-value upper Lipschitz bound for `porosityPhi (p - 1)` when `2 ≤ p`. -/
theorem abs_porosityPhi_sub_le {p : ℝ} (hp : 2 ≤ p) (a b : ℝ) :
    |porosityPhi (p - 1) a - porosityPhi (p - 1) b| ≤
      (p - 1) * (max |a| |b|) ^ (p - 2) * |a - b| := by
  have h1 := abs_porosityPhi_sub_le_of_one_le (by linarith : 1 ≤ p - 1) a b
  have hmax : max (|a| ^ (p - 1 - 1)) (|b| ^ (p - 1 - 1)) ≤ (max |a| |b|) ^ (p - 2) := by
    rw [show p - 1 - 1 = p - 2 by ring]
    exact max_le (Real.rpow_le_rpow (abs_nonneg a) (le_max_left _ _) (by linarith))
      (Real.rpow_le_rpow (abs_nonneg b) (le_max_right _ _) (by linarith))
  exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax (by linarith))
    (abs_nonneg _))

/-- Nonnegative homogeneity `porosityPhi (p - 1) (c * z) = c ^ (p - 1) * porosityPhi (p - 1) z`
for `1 < p` and `0 ≤ c`. -/
theorem porosityPhi_smul_of_nonneg {p c : ℝ} (hp : 1 < p) (hc : 0 ≤ c) (z : ℝ) :
    porosityPhi (p - 1) (c * z) = c ^ (p - 1) * porosityPhi (p - 1) z := by
  rw [porosityPhi_mul, porosityPhi_eq_rpow_of_nonneg (sub_pos.mpr hp) hc]

end SignedPowerBounds

/-! ### 3. Weighted Tail Space $\mathcal{L}_{sp}$ and Local $C^{1,1}$ Regularity -/

section TailAndC11

variable {n : ℕ}

private lemma measurable_porosityPhi (m : ℝ) : Measurable (porosityPhi m) := by
  have h : porosityPhi m = fun x : ℝ ↦ |x| ^ (m - 1) * x := funext (porosityPhi_def m)
  rw [h]; exact (measurable_id.norm.pow_const (m - 1)).mul measurable_id

private lemma rpow_add_le_two_rpow_mul {α a b : ℝ} (hα : 0 ≤ α) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ α ≤ 2 ^ α * (a ^ α + b ^ α) := by
  rcases le_or_gt a b with hle | hlt
  · calc (a + b) ^ α ≤ (2 * b) ^ α := Real.rpow_le_rpow (by linarith) (by linarith) hα
      _ = 2 ^ α * b ^ α := Real.mul_rpow zero_le_two hb
      _ ≤ 2 ^ α * (a ^ α + b ^ α) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg ha _)) (by positivity)
  · calc (a + b) ^ α ≤ (2 * a) ^ α := Real.rpow_le_rpow (by linarith) (by linarith) hα
      _ = 2 ^ α * a ^ α := Real.mul_rpow zero_le_two ha
      _ ≤ 2 ^ α * (a ^ α + b ^ α) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg hb _)) (by positivity)

private lemma aesm_div {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hf : AEStronglyMeasurable f μ) (hg : Measurable g) :
    AEStronglyMeasurable (fun y ↦ f y / g y) μ :=
  (hf.mul hg.inv.aestronglyMeasurable).congr (.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)

private lemma aestronglyMeasurable_rpow_div {α : ℝ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hf : AEStronglyMeasurable f μ) (hg : Measurable g) :
    AEStronglyMeasurable (fun y ↦ |f y| ^ α / g y) μ :=
  aesm_div ((continuous_abs.measurable.pow_const α).comp_aemeasurable
    hf.aemeasurable).aestronglyMeasurable hg

/-- Weighted fractional $p$-Laplacian tail space $\mathcal{L}_{sp}(\mathbb{R}^n)$. -/
def MemFracPTail (s p : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  AEStronglyMeasurable u volume ∧
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      |u y| ^ (p - 1) / (1 + ‖y‖ ^ ((n : ℝ) + s * p))) volume

theorem memFracPTail_def (s p : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    MemFracPTail s p u ↔ AEStronglyMeasurable u volume ∧
      Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        |u y| ^ (p - 1) / (1 + ‖y‖ ^ ((n : ℝ) + s * p))) volume := Iff.rfl

@[simp, grind =] theorem memFracPTail_iff {s p : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    MemFracPTail s p u ↔ AEStronglyMeasurable u volume ∧
      Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        |u y| ^ (p - 1) / (1 + ‖y‖ ^ ((n : ℝ) + s * p))) volume := Iff.rfl

/-- Every bounded a.e. strongly measurable function belongs to `MemFracPTail s p` (`0 < s`,
`1 ≤ p`). -/
theorem memFracPTail_of_bounded {s p : ℝ} (hs : 0 < s) (hp : 1 ≤ p)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_meas : AEStronglyMeasurable u volume)
    {B : ℝ} (hu_bdd : ∀ᵐ y ∂volume, |u y| ≤ B) : MemFracPTail s p u := by
  refine ⟨hu_meas, ?_⟩
  set α : ℝ := (n : ℝ) + s * p
  have hα_gt : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < α := by
    rw [finrank_euclideanSpace_fin]; have hsp : 0 < s * p := mul_pos hs (by linarith)
    dsimp only [α]; linarith
  have hα_nn : 0 ≤ α := by
    rw [finrank_euclideanSpace_fin] at hα_gt; linarith [Nat.cast_nonneg (α := ℝ) n]
  let M : ℝ := max B 0
  have hdom : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      M ^ (p - 1) * 2 ^ α * (1 + ‖y‖) ^ (-α)) volume :=
    (integrable_one_add_norm (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) hα_gt).const_mul _
  refine hdom.mono' (aestronglyMeasurable_rpow_div hu_meas
    (measurable_const.add (measurable_norm.pow_const α))) (hu_bdd.mono fun y hy ↦ ?_)
  have hpow : |u y| ^ (p - 1) ≤ M ^ (p - 1) :=
    Real.rpow_le_rpow (abs_nonneg _) (hy.trans (le_max_left B 0)) (sub_nonneg.mpr hp)
  have h1r : (1 + ‖y‖) ^ α ≤ 2 ^ α * (1 + ‖y‖ ^ α) := by
    simpa only [Real.one_rpow] using rpow_add_le_two_rpow_mul hα_nn zero_le_one (norm_nonneg y)
  have hinv : (1 + ‖y‖ ^ α)⁻¹ ≤ 2 ^ α * (1 + ‖y‖) ^ (-α) := by
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact h1r
  rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (by positivity)),
    div_eq_mul_inv]
  calc |u y| ^ (p - 1) * (1 + ‖y‖ ^ α)⁻¹ ≤ M ^ (p - 1) * (2 ^ α * (1 + ‖y‖) ^ (-α)) :=
        mul_le_mul hpow hinv (by positivity) (Real.rpow_nonneg (le_max_right _ _) _)
    _ = M ^ (p - 1) * 2 ^ α * (1 + ‖y‖) ^ (-α) := by ring

/-- `MemFracPTail s p` is closed under scalar multiplication. -/
theorem MemFracPTail.smul {s p : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemFracPTail s p u)
    (c : ℝ) : MemFracPTail s p (fun y ↦ c * u y) := by
  refine ⟨hu.1.const_mul c, ?_⟩
  have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦
      |c * u y| ^ (p - 1) / (1 + ‖y‖ ^ ((n : ℝ) + s * p))) =
      fun y ↦ |c| ^ (p - 1) * (|u y| ^ (p - 1) / (1 + ‖y‖ ^ ((n : ℝ) + s * p))) := by
    ext y; rw [abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg (u y)), mul_div_assoc]
  rw [heq]; exact hu.2.const_mul _

/-- `MemFracPTail s p` is invariant under isometric equivalences (`0 ≤ s`, `0 ≤ p`). -/
theorem MemFracPTail.comp_isometryEquiv {s p : ℝ} (hs : 0 ≤ s) (hp : 0 ≤ p)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemFracPTail s p u)
    (Φ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) : MemFracPTail s p (u ∘ Φ) := by
  have hmp : MeasurePreserving Φ volume volume := Φ.toRealAffineIsometryEquiv.measurePreserving
  have hu' := hu.1.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
  refine ⟨hu', ?_⟩
  set α : ℝ := (n : ℝ) + s * p
  have hα_nn : 0 ≤ α := add_nonneg (Nat.cast_nonneg n) (mul_nonneg hs hp)
  set C : ℝ := max (1 + 2 ^ α * ‖Φ 0‖ ^ α) (2 ^ α)
  have hdom := ((hmp.integrable_comp_emb Φ.toHomeomorph.measurableEmbedding).mpr hu.2).const_mul C
  refine hdom.mono' (aestronglyMeasurable_rpow_div hu'
    (measurable_const.add (measurable_norm.pow_const α))) (.of_forall fun y ↦ ?_)
  have hnorm_Φ : ‖Φ y‖ ≤ ‖y‖ + ‖Φ 0‖ := by
    calc ‖Φ y‖ = dist (Φ y) 0 := (dist_zero_right _).symm
      _ ≤ dist (Φ y) (Φ 0) + dist (Φ 0) 0 := dist_triangle _ _ _
      _ = ‖y‖ + ‖Φ 0‖ := by rw [Φ.dist_eq, dist_zero_right, dist_zero_right]
  have hpow_Φ : ‖Φ y‖ ^ α ≤ 2 ^ α * (‖y‖ ^ α + ‖Φ 0‖ ^ α) :=
    (Real.rpow_le_rpow (norm_nonneg _) hnorm_Φ hα_nn).trans
      (rpow_add_le_two_rpow_mul hα_nn (norm_nonneg y) (norm_nonneg _))
  have hden_le : 1 + ‖Φ y‖ ^ α ≤ C * (1 + ‖y‖ ^ α) := by
    have h1 : 1 + 2 ^ α * ‖Φ 0‖ ^ α ≤ C := le_max_left _ _
    have h2 : 2 ^ α ≤ C := le_max_right _ _
    nlinarith [Real.rpow_nonneg (norm_nonneg y) α]
  rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (by positivity)),
    Function.comp_apply, div_le_iff₀ (by positivity : 0 < 1 + ‖y‖ ^ α)]
  calc |u (Φ y)| ^ (p - 1) = (|u (Φ y)| ^ (p - 1) / (1 + ‖Φ y‖ ^ α)) * (1 + ‖Φ y‖ ^ α) := by
        field_simp [(by positivity : 0 < 1 + ‖Φ y‖ ^ α).ne']
    _ ≤ (|u (Φ y)| ^ (p - 1) / (1 + ‖Φ y‖ ^ α)) * (C * (1 + ‖y‖ ^ α)) :=
        mul_le_mul_of_nonneg_left hden_le (by positivity)
    _ = C * (|u (Φ y)| ^ (p - 1) / (1 + ‖Φ y‖ ^ α)) * (1 + ‖y‖ ^ α) := by ring

/-- `MemFracPTail s p` is preserved under `planeReflect lam`. -/
theorem MemFracPTail.comp_planeReflect [NeZero n] {s p : ℝ} (hs : 0 ≤ s) (hp : 0 ≤ p)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemFracPTail s p u) (lam : ℝ) :
    MemFracPTail s p (reflectedFun lam u) :=
  hu.comp_isometryEquiv hs hp (planeReflectIsometryEquiv lam)

/-- `MemFracPTail s p` is preserved under `dirReflect e lam` for unit `e`. -/
theorem MemFracPTail.comp_dirReflect {s p : ℝ} (hs : 0 ≤ s) (hp : 0 ≤ p)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemFracPTail s p u)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) (lam : ℝ) :
    MemFracPTail s p (fun y ↦ u (dirReflect e lam y)) :=
  hu.comp_isometryEquiv hs hp (dirReflectIsometryEquiv he lam)

/-- For `u ∈ MemFracPTail s p`, `1 ≤ p`, `0 < s`, `n ≥ 1`, and `ε > 0`, the fractional
$p$-Laplacian kernel is integrable on `(Metric.ball x ε)ᶜ`. -/
theorem MemFracPTail.integrableOn_kernel_compl_ball [NeZero n] {s p : ℝ} (hs : 0 < s)
    (hp : 1 ≤ p) {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemFracPTail s p u)
    (x : EuclideanSpace ℝ (Fin n)) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦
      porosityPhi (p - 1) (u x - u y) / ‖x - y‖ ^ ((n : ℝ) + s * p))
      (Metric.ball x ε)ᶜ volume := by
  set α : ℝ := (n : ℝ) + s * p
  have hα_pos : 0 < α := add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) (mul_pos hs (by linarith))
  have hcompl_rpow : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖x - y‖ ^ (-α))
      (Metric.ball x ε)ᶜ volume := by
    have h0 : IntegrableOn (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (-α))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (ε / 2))ᶜ volume := by
      rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (half_pos hε),
        finrank_euclideanSpace_fin]
      have hsp : 0 < s * p := mul_pos hs (by linarith); dsimp only [α]; linarith
    have hpre : (fun z : EuclideanSpace ℝ (Fin n) ↦ z + x) ⁻¹' (Metric.ball x ε)ᶜ ⊆
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (ε / 2))ᶜ := fun z hz ↦ by
      simp only [mem_compl_iff, mem_preimage, mem_ball, mem_closedBall, dist_eq_norm,
        add_sub_cancel_right, sub_zero, not_lt, not_le] at hz ⊢; linarith
    rw [← (measurePreserving_add_right (volume : Measure _) x).integrableOn_comp_preimage
      (MeasurableEquiv.addRight x).measurableEmbedding]
    exact (h0.mono_set hpre).congr (.of_forall fun z ↦ by simp [norm_neg])
  set M : ℝ := ‖x‖ / ε + 1
  set K : ℝ := ε⁻¹ ^ α + M ^ α
  have htail_dom : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦
      2 ^ (p - 1) * (|u x| ^ (p - 1) * ‖x - y‖ ^ (-α) +
        K * (|u y| ^ (p - 1) / (1 + ‖y‖ ^ α)))) (Metric.ball x ε)ᶜ volume :=
    ((hcompl_rpow.const_mul (|u x| ^ (p - 1))).add ((hu.2.integrableOn).const_mul K)).const_mul _
  have hmeas : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin n) ↦
      porosityPhi (p - 1) (u x - u y) / ‖x - y‖ ^ α) (volume.restrict (Metric.ball x ε)ᶜ) :=
    aesm_div ((measurable_porosityPhi (p - 1)).comp_aemeasurable
      (aestronglyMeasurable_const.sub hu.1.restrict).aemeasurable).aestronglyMeasurable
      ((continuous_const.sub continuous_id).measurable.norm.pow_const α)
  refine htail_dom.mono' hmeas ((ae_restrict_iff' isOpen_ball.isClosed_compl.measurableSet).mpr
    (.of_forall fun y hy ↦ ?_))
  have hxy_ge : ε ≤ ‖x - y‖ := by
    simpa only [mem_compl_iff, mem_ball, dist_comm, dist_eq_norm, not_lt] using hy
  have hxy_pos : 0 < ‖x - y‖ := hε.trans_le hxy_ge
  have habs_phi : |porosityPhi (p - 1) (u x - u y)| ≤ |u x - u y| ^ (p - 1) := by
    rcases hp.eq_or_lt with rfl | hp_gt
    · rw [sub_self, porosityPhi_def, zero_sub]
      by_cases hz : u x - u y = 0
      · simp [hz]
      · rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), Real.rpow_neg_one,
          inv_mul_cancel₀ (abs_ne_zero.mpr hz), Real.rpow_zero]
    · rw [abs_porosityPhi (sub_pos.mpr hp_gt)]
  have hdiff_pow : |u x - u y| ^ (p - 1) ≤ 2 ^ (p - 1) * (|u x| ^ (p - 1) + |u y| ^ (p - 1)) :=
    (Real.rpow_le_rpow (abs_nonneg _) (abs_sub _ _) (sub_nonneg.mpr hp)).trans
      (rpow_add_le_two_rpow_mul (sub_nonneg.mpr hp) (abs_nonneg _) (abs_nonneg _))
  have hden_cmp : 1 + ‖y‖ ^ α ≤ K * ‖x - y‖ ^ α := by
    have h1 : 1 ≤ ε⁻¹ ^ α * ‖x - y‖ ^ α := by
      rw [← Real.mul_rpow (inv_nonneg.mpr hε.le) hxy_pos.le]
      exact Real.one_le_rpow (by rw [← div_eq_inv_mul, one_le_div hε]; exact hxy_ge) hα_pos.le
    have hy_le : ‖y‖ ≤ M * ‖x - y‖ := by
      calc ‖y‖ = ‖x - (x - y)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖x‖ + ‖x - y‖ := norm_sub_le _ _
        _ = (‖x‖ / ‖x - y‖ + 1) * ‖x - y‖ := by field_simp [hxy_pos.ne']
        _ ≤ (‖x‖ / ε + 1) * ‖x - y‖ := by
            have := div_le_div_of_nonneg_left (norm_nonneg x) hε hxy_ge; nlinarith [hxy_pos]
    have h2 : ‖y‖ ^ α ≤ M ^ α * ‖x - y‖ ^ α := by
      rw [← Real.mul_rpow (by positivity) hxy_pos.le]
      exact Real.rpow_le_rpow (norm_nonneg y) hy_le hα_pos.le
    calc 1 + ‖y‖ ^ α ≤ ε⁻¹ ^ α * ‖x - y‖ ^ α + M ^ α * ‖x - y‖ ^ α := add_le_add h1 h2
      _ = K * ‖x - y‖ ^ α := by ring
  have hinv_den : (‖x - y‖ ^ α)⁻¹ ≤ K / (1 + ‖y‖ ^ α) := by
    rw [inv_eq_one_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hxy_pos α) (by positivity), one_mul]
    exact hden_cmp
  rw [norm_div, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), div_eq_mul_inv]
  calc |porosityPhi (p - 1) (u x - u y)| * (‖x - y‖ ^ α)⁻¹
      ≤ 2 ^ (p - 1) * (|u x| ^ (p - 1) + |u y| ^ (p - 1)) * (‖x - y‖ ^ α)⁻¹ :=
        mul_le_mul_of_nonneg_right (habs_phi.trans hdiff_pow) (by positivity)
    _ = 2 ^ (p - 1) * (|u x| ^ (p - 1) * (‖x - y‖ ^ α)⁻¹ +
          |u y| ^ (p - 1) * (‖x - y‖ ^ α)⁻¹) := by ring
    _ ≤ 2 ^ (p - 1) * (|u x| ^ (p - 1) * ‖x - y‖ ^ (-α) +
          K * (|u y| ^ (p - 1) / (1 + ‖y‖ ^ α))) := by
        refine mul_le_mul_of_nonneg_left (add_le_add (by rw [Real.rpow_neg (norm_nonneg _)]) ?_)
          (by positivity)
        calc |u y| ^ (p - 1) * (‖x - y‖ ^ α)⁻¹
            ≤ |u y| ^ (p - 1) * (K / (1 + ‖y‖ ^ α)) :=
              mul_le_mul_of_nonneg_left hinv_den (Real.rpow_nonneg (abs_nonneg _) _)
          _ = K * (|u y| ^ (p - 1) / (1 + ‖y‖ ^ α)) := by ring

/-- Local $C^{1,1}$ regularity on `Ω ⊆ EuclideanSpace ℝ (Fin n)`. -/
def IsLocallyC11 (Ω : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x ∈ Ω, ∃ r > 0, Metric.ball x r ⊆ Ω ∧ DifferentiableOn ℝ u (Metric.ball x r) ∧
    ∃ L : ℝ≥0, LipschitzOnWith L (fderiv ℝ u) (Metric.ball x r)

theorem isLocallyC11_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsLocallyC11 Ω u ↔ ∀ x ∈ Ω, ∃ r > 0, Metric.ball x r ⊆ Ω ∧
      DifferentiableOn ℝ u (Metric.ball x r) ∧
        ∃ L : ℝ≥0, LipschitzOnWith L (fderiv ℝ u) (Metric.ball x r) := Iff.rfl

@[simp, grind =] theorem isLocallyC11_iff {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsLocallyC11 Ω u ↔ ∀ x ∈ Ω, ∃ r > 0, Metric.ball x r ⊆ Ω ∧
      DifferentiableOn ℝ u (Metric.ball x r) ∧
        ∃ L : ℝ≥0, LipschitzOnWith L (fderiv ℝ u) (Metric.ball x r) := Iff.rfl

/-- Every `C^2` function on an open set `Ω` belongs to `IsLocallyC11 Ω`. -/
theorem isLocallyC11_of_contDiff {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 2 u) : IsLocallyC11 Ω u := by
  intro x hx; obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hΩ x hx
  have hudiff : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hfd_c1 : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (m := (1 : ℕ∞)) (by norm_num)
  have hfd_diff : Differentiable ℝ (fderiv ℝ u) := hfd_c1.differentiable one_ne_zero
  obtain ⟨C, hC⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn
    (hfd_c1.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨r, hr, hsub, hudiff.differentiableOn, ⟨max C 0, le_max_right C 0⟩,
    (convex_ball x r).lipschitzOnWith_of_nnNorm_fderiv_le (fun y _ ↦ hfd_diff.differentiableAt)
      fun y hy ↦ (hC y (Metric.ball_subset_closedBall hy)).trans (le_max_left C 0)⟩

/-- A locally $C^{1,1}$ function on `Ω` is differentiable at every point `x ∈ Ω`. -/
theorem IsLocallyC11.differentiableAt {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsLocallyC11 Ω u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) : DifferentiableAt ℝ u x := by
  obtain ⟨r, hr, _, hdiff, _⟩ := hu x hx; exact hdiff.differentiableAt (Metric.ball_mem_nhds x hr)

private lemma abs_sub_fderiv_le_of_lipschitzOnWith {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} {r : ℝ} {L : ℝ≥0}
    (hdiff : DifferentiableOn ℝ u (Metric.ball x r))
    (hlip : LipschitzOnWith L (fderiv ℝ u) (Metric.ball x r)) (hy : y ∈ Metric.ball x r) :
    |u y - u x - fderiv ℝ u x (y - x)| ≤ (L : ℝ) * ‖y - x‖ ^ 2 := by
  have hr : 0 < r := Metric.pos_of_mem_ball hy
  let g : ℝ → ℝ := fun t ↦ u (x + t • (y - x)) - t * fderiv ℝ u x (y - x)
  let g' : ℝ → ℝ := fun t ↦ (fderiv ℝ u (x + t • (y - x)) - fderiv ℝ u x) (y - x)
  have hmem_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • (y - x) ∈ Metric.ball x r := fun t ht ↦ by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (by simpa [dist_eq_norm] using hy)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    have hud := (hdiff _ (hmem_seg t ht)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (hmem_seg t ht))
    exact ((hud.hasFDerivAt.comp_hasDerivAt t hline).sub
      (by simpa using (hasDerivAt_id t).mul_const (fderiv ℝ u x (y - x)))).congr_deriv
      (by simp [g'])
  have hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖g' t‖ ≤ (L : ℝ) * ‖y - x‖ ^ 2 := fun t ht ↦ by
    have hlip_t := hlip.dist_le_mul _ (hmem_seg t ht) x (Metric.mem_ball_self hr)
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht.1] at hlip_t
    calc ‖g' t‖ ≤ ‖fderiv ℝ u (x + t • (y - x)) - fderiv ℝ u x‖ * ‖y - x‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ((L : ℝ) * (t * ‖y - x‖)) * ‖y - x‖ := mul_le_mul_of_nonneg_right hlip_t (norm_nonneg _)
      _ = t * ((L : ℝ) * ‖y - x‖ ^ 2) := by ring
      _ ≤ (L : ℝ) * ‖y - x‖ ^ 2 := mul_le_of_le_one_left (by positivity) ht.2
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hderiv t ht).hasDerivWithinAt) hbd
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  rw [show g 1 = u y - fderiv ℝ u x (y - x) by simp [g], show g 0 = u x by simp [g],
    Real.norm_eq_abs, show ‖(1 : ℝ) - 0‖ = 1 by norm_num, mul_one,
    show u y - fderiv ℝ u x (y - x) - u x = u y - u x - fderiv ℝ u x (y - x) by ring] at hmvt
  exact hmvt

/-- Quadratic Taylor remainder estimate for `IsLocallyC11 Ω u` via the mean value theorem. -/
theorem IsLocallyC11.abs_sub_fderiv_le {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsLocallyC11 Ω u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    ∃ r > 0, Metric.ball x r ⊆ Ω ∧ ∃ L : ℝ≥0, ∀ y ∈ Metric.ball x r,
      |u y - u x - fderiv ℝ u x (y - x)| ≤ (L : ℝ) * ‖y - x‖ ^ 2 := by
  obtain ⟨r, hr, hsub, hdiff, L, hlip⟩ := hu x hx
  exact ⟨r, hr, hsub, L, fun y hy ↦ abs_sub_fderiv_le_of_lipschitzOnWith hdiff hlip hy⟩

/-- `IsLocallyC11 Ω` is closed under scalar multiplication. -/
theorem IsLocallyC11.smul {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsLocallyC11 Ω u) (c : ℝ) : IsLocallyC11 Ω (fun y ↦ c * u y) := by
  intro x hx; obtain ⟨r, hr, hsub, hdiff, L, hlip⟩ := hu x hx
  refine ⟨r, hr, hsub, hdiff.const_mul c, ‖c‖₊ * L, fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  have hd₁ := hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds hy₁)
  have hd₂ := hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds hy₂)
  have hbd : dist (fderiv ℝ (fun y ↦ c * u y) y₁) (fderiv ℝ (fun y ↦ c * u y) y₂) ≤
      ((‖c‖₊ * L : ℝ≥0) : ℝ) * dist y₁ y₂ := by
    rw [dist_eq_norm, fderiv_const_mul hd₁, fderiv_const_mul hd₂, ← smul_sub, norm_smul,
      Real.norm_eq_abs]
    calc |c| * ‖fderiv ℝ u y₁ - fderiv ℝ u y₂‖ ≤ |c| * ((L : ℝ) * dist y₁ y₂) :=
          mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hlip.dist_le_mul _ hy₁ _ hy₂)
            (abs_nonneg c)
      _ = ((‖c‖₊ * L : ℝ≥0) : ℝ) * dist y₁ y₂ := by push_cast; simp [Real.norm_eq_abs, mul_assoc]
  calc edist (fderiv ℝ (fun y ↦ c * u y) y₁) (fderiv ℝ (fun y ↦ c * u y) y₂)
      = ENNReal.ofReal (dist _ _) := edist_dist _ _
    _ ≤ ENNReal.ofReal (((‖c‖₊ * L : ℝ≥0) : ℝ) * dist y₁ y₂) := ENNReal.ofReal_le_ofReal hbd
    _ = ((‖c‖₊ * L : ℝ≥0) : ℝ≥0∞) * edist y₁ y₂ := by
        rw [edist_dist, ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
          ENNReal.coe_mul]

/-- `IsLocallyC11` is invariant under isometric equivalences. -/
theorem IsLocallyC11.comp_isometryEquiv {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsLocallyC11 Ω u)
    (Φ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) :
    IsLocallyC11 (Φ ⁻¹' Ω) (u ∘ Φ) := by
  intro x hx; obtain ⟨r, hr, hsub, hdiff, L, hlip⟩ := hu (Φ x) hx
  let T := Φ.toRealLinearIsometryEquiv
  have hΦ_eq : (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = fun y ↦ T y + Φ 0 := by
    ext y i; simp [T]
  have hΦ_fd : ∀ y, HasFDerivAt Φ T.toContinuousLinearMap y := fun y ↦ by
    rw [hΦ_eq]; exact T.toContinuousLinearMap.hasFDerivAt.add_const (Φ 0)
  have hmaps : MapsTo Φ (Metric.ball x r) (Metric.ball (Φ x) r) := fun y hy ↦ by
    simpa only [Metric.mem_ball, Φ.dist_eq] using hy
  refine ⟨r, hr, fun y hy ↦ hsub (hmaps hy),
    hdiff.comp (fun y _ ↦ (hΦ_fd y).differentiableAt.differentiableWithinAt) hmaps, L,
    fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  have hd₁ := hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds (hmaps hy₁))
  have hd₂ := hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds (hmaps hy₂))
  have hT : ‖T.toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp [T.norm_map]
  have hbd : dist (fderiv ℝ (u ∘ Φ) y₁) (fderiv ℝ (u ∘ Φ) y₂) ≤ (L : ℝ) * dist y₁ y₂ := by
    rw [dist_eq_norm, (hd₁.hasFDerivAt.comp y₁ (hΦ_fd y₁)).fderiv,
      (hd₂.hasFDerivAt.comp y₂ (hΦ_fd y₂)).fderiv, ← ContinuousLinearMap.sub_comp]
    calc ‖(fderiv ℝ u (Φ y₁) - fderiv ℝ u (Φ y₂)).comp T.toContinuousLinearMap‖
        ≤ ‖fderiv ℝ u (Φ y₁) - fderiv ℝ u (Φ y₂)‖ * ‖T.toContinuousLinearMap‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ u (Φ y₁) - fderiv ℝ u (Φ y₂)‖ * 1 :=
          mul_le_mul_of_nonneg_left hT (norm_nonneg _)
      _ ≤ (L : ℝ) * dist y₁ y₂ := by
          rw [mul_one, ← dist_eq_norm, ← Φ.dist_eq y₁ y₂]
          exact hlip.dist_le_mul _ (hmaps hy₁) _ (hmaps hy₂)
  calc edist (fderiv ℝ (u ∘ Φ) y₁) (fderiv ℝ (u ∘ Φ) y₂)
      = ENNReal.ofReal (dist _ _) := edist_dist _ _
    _ ≤ ENNReal.ofReal ((L : ℝ) * dist y₁ y₂) := ENNReal.ofReal_le_ofReal hbd
    _ = (L : ℝ≥0∞) * edist y₁ y₂ := by
        rw [edist_dist, ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]

/-- `IsLocallyC11` is preserved under coordinate-0 hyperplane reflection `planeReflect lam`. -/
theorem IsLocallyC11.comp_planeReflect [NeZero n] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsLocallyC11 Ω u) (lam : ℝ) :
    IsLocallyC11 (planeReflect lam ⁻¹' Ω) (reflectedFun lam u) :=
  hu.comp_isometryEquiv (planeReflectIsometryEquiv lam)

/-- `IsLocallyC11` is preserved under unit-direction reflection `dirReflect e lam`. -/
theorem IsLocallyC11.comp_dirReflect {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsLocallyC11 Ω u)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) (lam : ℝ) :
    IsLocallyC11 (dirReflect e lam ⁻¹' Ω) (fun y ↦ u (dirReflect e lam y)) :=
  hu.comp_isometryEquiv (dirReflectIsometryEquiv he lam)

end TailAndC11

/-! ### 4. Pointwise Cauchy Principal Value Fractional $p$-Laplacian -/

section FractionalPLaplacian

variable {n : ℕ}

/-- Truncated fractional $p$-Laplacian integral at radius `ε` around `x`. -/
def fracPLaplacianTrunc (s p : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ε : ℝ) : ℝ :=
  ∫ y in (Metric.ball x ε)ᶜ, porosityPhi (p - 1) (u x - u y) / ‖x - y‖ ^ ((n : ℝ) + s * p)

theorem fracPLaplacianTrunc_def (s p : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ε : ℝ) :
    fracPLaplacianTrunc s p u x ε = ∫ y in (Metric.ball x ε)ᶜ,
      porosityPhi (p - 1) (u x - u y) / ‖x - y‖ ^ ((n : ℝ) + s * p) := by rfl

/-- Convergence of `fracPLaplacianTrunc s p u x ε` as `ε → 0⁺` to `v`. -/
def HasFracPLaplacianPV (s p : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (v : ℝ) : Prop :=
  Filter.Tendsto (fracPLaplacianTrunc s p u x) (nhdsWithin 0 (Set.Ioi 0)) (nhds v)

theorem hasFracPLaplacianPV_def (s p : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (v : ℝ) :
    HasFracPLaplacianPV s p u x v ↔
      Filter.Tendsto (fracPLaplacianTrunc s p u x) (nhdsWithin 0 (Set.Ioi 0)) (nhds v) := Iff.rfl

@[simp, grind =] theorem hasFracPLaplacianPV_iff {s p : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {v : ℝ} :
    HasFracPLaplacianPV s p u x v ↔
      Filter.Tendsto (fracPLaplacianTrunc s p u x) (nhdsWithin 0 (Set.Ioi 0)) (nhds v) := Iff.rfl

/-- Unnormalized Cauchy principal value fractional $p$-Laplacian of `u` at `x`. -/
def fracPLaplacianPV (s p : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  limUnder (nhdsWithin 0 (Set.Ioi 0)) (fracPLaplacianTrunc s p u x)

theorem fracPLaplacianPV_def (s p : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    fracPLaplacianPV s p u x =
      limUnder (nhdsWithin 0 (Set.Ioi 0)) (fracPLaplacianTrunc s p u x) := by rfl

/-- Normalized pointwise Cauchy principal value fractional $p$-Laplacian `C * P.V. ∫ ...`. -/
def fracPLaplacian (C s p : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := C * fracPLaplacianPV s p u x

theorem fracPLaplacian_def (C s p : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    fracPLaplacian C s p u x = C * fracPLaplacianPV s p u x := by rfl

/-- Any limit of `fracPLaplacianTrunc s p u x` along `𝓝[>] 0` equals `fracPLaplacianPV s p u x`. -/
theorem HasFracPLaplacianPV.eq_fracPLaplacianPV {s p : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {v : ℝ} (h : HasFracPLaplacianPV s p u x v) :
    v = fracPLaplacianPV s p u x := h.limUnder_eq.symm

private lemma kernel_sub_linear_bound {s p r : ℝ} (hp : 2 ≤ p) (hr : 0 < r)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x h : EuclideanSpace ℝ (Fin n)} {L : ℝ≥0}
    (hdiff : DifferentiableOn ℝ u (Metric.ball x r))
    (hlip : LipschitzOnWith L (fderiv ℝ u) (Metric.ball x r))
    (hh : h ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) :
    |porosityPhi (p - 1) (u x - u (x + h)) / ‖h‖ ^ ((n : ℝ) + s * p) -
      porosityPhi (p - 1) (-fderiv ℝ u x h) / ‖h‖ ^ ((n : ℝ) + s * p)| ≤
      ((p - 1) * ((L : ℝ) * r + ‖fderiv ℝ u x‖) ^ (p - 2) * (L : ℝ)) *
        ‖h‖ ^ (-(n : ℝ) + p * (1 - s)) := by
  set α : ℝ := (n : ℝ) + s * p
  set M : ℝ := (L : ℝ) * r + ‖fderiv ℝ u x‖
  set C : ℝ := (p - 1) * M ^ (p - 2) * (L : ℝ)
  have hM : 0 ≤ M := by positivity
  have hC_nn : 0 ≤ C := mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hM _)) L.coe_nonneg
  by_cases h0 : h = 0
  · subst h0; simp only [add_zero, sub_self, map_zero, neg_zero, porosityPhi_zero, zero_div,
      abs_zero]; exact mul_nonneg hC_nn (Real.rpow_nonneg (norm_nonneg _) _)
  have hxh_mem : x + h ∈ Metric.ball x r := by
    simpa only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using hh
  have hxh_norm : ‖h‖ < r := by simpa only [Metric.mem_ball, dist_eq_norm, sub_zero] using hh
  have htaylor : |u (x + h) - u x - fderiv ℝ u x h| ≤ (L : ℝ) * ‖h‖ ^ 2 := by
    simpa only [add_sub_cancel_left] using abs_sub_fderiv_le_of_lipschitzOnWith hdiff hlip hxh_mem
  have hfd : |fderiv ℝ u x h| ≤ ‖fderiv ℝ u x‖ * ‖h‖ := by
    simpa only [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (fderiv ℝ u x) h
  have huxh_bd : |u x - u (x + h)| ≤ M * ‖h‖ := by
    calc |u x - u (x + h)| = |-(u (x + h) - u x - fderiv ℝ u x h) - fderiv ℝ u x h| := by ring_nf
      _ ≤ (L : ℝ) * ‖h‖ ^ 2 + ‖fderiv ℝ u x‖ * ‖h‖ :=
          (abs_sub _ _).trans (by simpa only [abs_neg] using add_le_add htaylor hfd)
      _ ≤ M * ‖h‖ := by
          rw [add_mul, sq, ← mul_assoc]
          exact add_le_add (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hxh_norm.le L.coe_nonneg) (norm_nonneg h)) le_rfl
  have hfd_bd : |-fderiv ℝ u x h| ≤ M * ‖h‖ := by
    rw [abs_neg]; exact hfd.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (mul_nonneg L.coe_nonneg hr.le)) (norm_nonneg h))
  have hmvt := abs_porosityPhi_sub_le hp (u x - u (x + h)) (-fderiv ℝ u x h)
  have hmax : (max |u x - u (x + h)| |-fderiv ℝ u x h|) ^ (p - 2) ≤ (M * ‖h‖) ^ (p - 2) :=
    Real.rpow_le_rpow (le_max_of_le_left (abs_nonneg _)) (max_le huxh_bd hfd_bd) (by linarith)
  have hdiff_eq : |(u x - u (x + h)) - (-fderiv ℝ u x h)| = |u (x + h) - u x - fderiv ℝ u x h| :=
    by rw [← abs_neg]; congr 1; ring
  have hnum_bd : |porosityPhi (p - 1) (u x - u (x + h)) - porosityPhi (p - 1) (-fderiv ℝ u x h)| ≤
      C * ‖h‖ ^ p := by
    rw [hdiff_eq] at hmvt
    calc _ ≤ (p - 1) * (M * ‖h‖) ^ (p - 2) * ((L : ℝ) * ‖h‖ ^ 2) :=
          hmvt.trans (mul_le_mul (mul_le_mul_of_nonneg_left hmax (by linarith)) htaylor
            (abs_nonneg _) (mul_nonneg (by linarith) (Real.rpow_nonneg (by positivity) _)))
      _ = C * (‖h‖ ^ (p - 2) * ‖h‖ ^ 2) := by rw [Real.mul_rpow hM (norm_nonneg h)]; ring
      _ = C * ‖h‖ ^ p := by
          rw [← Real.rpow_two, ← Real.rpow_add (norm_pos_iff.mpr h0), sub_add_cancel]
  rw [← sub_div, abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  calc _ ≤ (C * ‖h‖ ^ p) / ‖h‖ ^ α := by gcongr
    _ = C * (‖h‖ ^ p / ‖h‖ ^ α) := mul_div_assoc _ _ _
    _ = C * ‖h‖ ^ (-(n : ℝ) + p * (1 - s)) := by
        rw [← Real.rpow_sub (norm_pos_iff.mpr h0)]; congr 2; dsimp only [α]; ring

private lemma setIntegral_annulus_linear_kernel_eq_zero (α p r ε : ℝ)
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    ∫ h in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r \ Metric.ball 0 ε,
      porosityPhi (p - 1) (-T h) / ‖h‖ ^ α = 0 := by
  let F₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun h ↦ porosityPhi (p - 1) (-T h) / ‖h‖ ^ α
  have hneg_pre : ⇑(LinearIsometryEquiv.neg ℝ : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] _) ⁻¹'
      (Metric.ball 0 r \ Metric.ball 0 ε) = Metric.ball 0 r \ Metric.ball 0 ε := by
    ext h; simp [dist_eq_norm]
  have h_eq := (LinearIsometryEquiv.neg ℝ).measurePreserving.setIntegral_preimage_emb
    (LinearIsometryEquiv.neg ℝ).toHomeomorph.measurableEmbedding F₀
    (Metric.ball 0 r \ Metric.ball 0 ε)
  rw [hneg_pre] at h_eq
  have hodd : ∫ h in Metric.ball 0 r \ Metric.ball 0 ε, F₀ (-h) =
      -∫ h in Metric.ball 0 r \ Metric.ball 0 ε, F₀ h := by
    have hpt : ∀ h, F₀ (-h) = -F₀ h := fun h ↦ by
      simp only [F₀, map_neg, neg_neg, porosityPhi_neg, norm_neg, neg_div]
    simp_rw [hpt, integral_neg]
  simp only [LinearIsometryEquiv.coe_neg] at h_eq
  change ∫ h in Metric.ball 0 r \ Metric.ball 0 ε, F₀ h = 0; linarith

/-- Existence and convergence of the Cauchy principal value fractional $p$-Laplacian for
`u ∈ IsLocallyC11 Ω u ∩ MemFracPTail s p` at every `x ∈ Ω` (`0 < s < 1`, `2 ≤ p`, `n ≥ 1`). -/
theorem hasFracPLaplacianPV_of_isLocallyC11 [NeZero n] {s p : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hp : 2 ≤ p) {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hc11 : IsLocallyC11 Ω u) (htail : MemFracPTail s p u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    HasFracPLaplacianPV s p u x (fracPLaplacianPV s p u x) := by
  suffices hEx : ∃ v, HasFracPLaplacianPV s p u x v by
    obtain ⟨v, hv⟩ := hEx; exact hv.eq_fracPLaplacianPV ▸ hv
  obtain ⟨r, hr, _, hdiff, L, hlip⟩ := hc11 x hx
  set α : ℝ := (n : ℝ) + s * p
  set C : ℝ := (p - 1) * ((L : ℝ) * r + ‖fderiv ℝ u x‖) ^ (p - 2) * (L : ℝ)
  set γ : ℝ := -(n : ℝ) + p * (1 - s)
  let K : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ porosityPhi (p - 1) (u x - u y) / ‖x - y‖ ^ α
  let F₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun h ↦ porosityPhi (p - 1) (-fderiv ℝ u x h) / ‖h‖ ^ α
  let R : EuclideanSpace ℝ (Fin n) → ℝ := fun h ↦ K (x + h) - F₀ h
  have hK_ext : IntegrableOn K (Metric.ball x r)ᶜ volume :=
    htail.integrableOn_kernel_compl_ball hs0 (by linarith) x hr
  have hγ_gt : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < γ := by
    rw [finrank_euclideanSpace_fin]
    have hps : 0 < p * (1 - s) := mul_pos (by linarith) (sub_pos.mpr hs1); dsimp only [γ]; linarith
  have hR_meas : AEStronglyMeasurable R (volume.restrict (Metric.ball 0 r)) := by
    have h1 : AEStronglyMeasurable (fun h ↦ porosityPhi (p - 1) (u x - u (x + h)) / ‖h‖ ^ α)
        (volume.restrict (Metric.ball 0 r)) :=
      aesm_div ((measurable_porosityPhi (p - 1)).comp_aemeasurable
        (aestronglyMeasurable_const.sub (htail.1.comp_quasiMeasurePreserving
          (measurePreserving_add_left (volume : Measure _) x).quasiMeasurePreserving).restrict
          ).aemeasurable).aestronglyMeasurable (measurable_norm.pow_const α)
    have h2 : AEStronglyMeasurable F₀ (volume.restrict (Metric.ball 0 r)) :=
      aesm_div (((measurable_porosityPhi (p - 1)).comp
        (fderiv ℝ u x).continuous.neg.measurable).aemeasurable).aestronglyMeasurable
        (measurable_norm.pow_const α)
    exact (h1.sub h2).congr (.of_forall fun h ↦ by simp [R, K, norm_neg])
  have hR_bound : ∀ h ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, |R h| ≤ C * ‖h‖ ^ γ :=
    fun h hh ↦ by
      simpa only [R, K, F₀, sub_add_cancel_left, norm_neg] using
        kernel_sub_linear_bound (s := s) hp hr hdiff hlip hh
  have hR_int : IntegrableOn R (Metric.ball 0 r) volume :=
    ((TauCeti.integrableOn_norm_rpow_ball (E := EuclideanSpace ℝ (Fin n)) (mu := volume)
      hγ_gt (R := r)).const_mul C).mono' hR_meas
      ((ae_restrict_iff' isOpen_ball.measurableSet).mpr (.of_forall fun h hh ↦ by
        rw [Real.norm_eq_abs]; exact hR_bound h hh))
  refine ⟨(∫ y in (Metric.ball x r)ᶜ, K y) + ∫ h in Metric.ball 0 r, R h, ?_⟩
  have hevent : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      fracPLaplacianTrunc s p u x ε = (∫ y in (Metric.ball x r)ᶜ, K y) +
        ((∫ h in Metric.ball 0 r, R h) - ∫ h in Metric.ball 0 ε, R h) := by
    filter_upwards [Ioo_mem_nhdsGT hr] with ε ⟨hε0, hεr⟩
    have hK_ann : IntegrableOn K (Metric.ball x r \ Metric.ball x ε) volume :=
      (htail.integrableOn_kernel_compl_ball hs0 (by linarith) x hε0).mono_set (fun _ hy ↦ hy.2)
    have hunion : (Metric.ball x ε)ᶜ =
        (Metric.ball x r)ᶜ ∪ (Metric.ball x r \ Metric.ball x ε) := by
      ext y; simp only [mem_compl_iff, mem_union, Set.mem_sdiff, mem_ball]
      exact ⟨fun h ↦ by_cases (fun h' ↦ Or.inr ⟨h', h⟩) Or.inl,
        fun h ↦ h.elim (fun h' hε' ↦ h' (hε'.trans hεr)) (·.2)⟩
    have hsplit : fracPLaplacianTrunc s p u x ε =
        (∫ y in (Metric.ball x r)ᶜ, K y) + ∫ y in Metric.ball x r \ Metric.ball x ε, K y := by
      rw [fracPLaplacianTrunc_def]; change ∫ y in (Metric.ball x ε)ᶜ, K y = _
      rw [hunion, setIntegral_union (disjoint_compl_left_iff_subset.mpr sdiff_subset)
        (MeasurableSet.diff measurableSet_ball measurableSet_ball) hK_ext hK_ann]
    have hpre : (fun h : EuclideanSpace ℝ (Fin n) ↦ x + h) ⁻¹'
        (Metric.ball x r \ Metric.ball x ε) = Metric.ball 0 r \ Metric.ball 0 ε := by
      ext h; simp [dist_eq_norm]
    have hmp := measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin n))) x
    have hemb := (MeasurableEquiv.addLeft x).measurableEmbedding
    have hF_ann : IntegrableOn (fun h ↦ K (x + h)) (Metric.ball 0 r \ Metric.ball 0 ε) volume := by
      rw [← hpre]; exact (hmp.integrableOn_comp_preimage hemb).mpr hK_ann
    have hF0_ann : IntegrableOn F₀ (Metric.ball 0 r \ Metric.ball 0 ε) volume :=
      (hF_ann.sub (hR_int.mono_set sdiff_subset)).congr (.of_forall fun h ↦ by simp [R])
    have htr : ∫ y in Metric.ball x r \ Metric.ball x ε, K y =
        ∫ h in Metric.ball 0 r \ Metric.ball 0 ε, K (x + h) := by
      rw [← hpre, ← hmp.setIntegral_preimage_emb hemb]
    rw [hsplit, htr, show (fun h ↦ K (x + h)) = fun h ↦ R h + F₀ h by ext h; simp [R],
      integral_add (hR_int.mono_set sdiff_subset) hF0_ann,
      setIntegral_annulus_linear_kernel_eq_zero α p r ε (fderiv ℝ u x), add_zero,
      setIntegral_sdiff measurableSet_ball hR_int (Metric.ball_subset_ball hεr.le)]
  have hlim_ball : Tendsto (fun ε : ℝ ↦ ∫ h in Metric.ball 0 ε, R h)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hexp : 0 < (n : ℝ) + γ := by
      have := hγ_gt; rw [finrank_euclideanSpace_fin] at this; linarith
    have hpow : Tendsto (fun ε : ℝ ↦ ε ^ ((n : ℝ) + γ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa [Real.zero_rpow hexp.ne'] using
        ((continuous_id.rpow_const fun _ ↦ Or.inr hexp.le).tendsto 0).mono_left nhdsWithin_le_nhds
    have hdom : Tendsto (fun ε : ℝ ↦ C * ((n : ℝ) *
        (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 1) *
        (ε ^ ((n : ℝ) + γ) / ((n : ℝ) + γ)))) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using ((hpow.div_const ((n : ℝ) + γ)).const_mul ((n : ℝ) *
        (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 1))).const_mul C
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [Ioo_mem_nhdsGT hr] with ε ⟨hε0, hεr⟩
    have hsub := Metric.ball_subset_ball (x := (0 : EuclideanSpace ℝ (Fin n))) hεr.le
    calc ‖∫ h in Metric.ball 0 ε, R h‖ ≤ ∫ h in Metric.ball 0 ε, ‖R h‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ h in Metric.ball 0 ε, C * ‖h‖ ^ γ := setIntegral_mono_on (hR_int.mono_set hsub).norm
          ((TauCeti.integrableOn_norm_rpow_ball hγ_gt (R := ε)).const_mul C)
          isOpen_ball.measurableSet fun h hh ↦ by rw [Real.norm_eq_abs]; exact hR_bound h (hsub hh)
      _ = _ := by rw [integral_const_mul, TauCeti.integral_norm_rpow_ball hγ_gt hε0.le,
          finrank_euclideanSpace_fin]
  have hlim_tot : Tendsto (fun ε : ℝ ↦ (∫ y in (Metric.ball x r)ᶜ, K y) +
      ((∫ h in Metric.ball 0 r, R h) - ∫ h in Metric.ball 0 ε, R h))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((∫ y in (Metric.ball x r)ᶜ, K y) + ∫ h in Metric.ball 0 r, R h)) := by
    simpa only [sub_zero] using tendsto_const_nhds.add (tendsto_const_nhds.sub hlim_ball)
  exact hlim_tot.congr' (hevent.mono fun _ h ↦ h.symm)

/-- Truncated scaling homogeneity `fracPLaplacianTrunc s p (c * u) x ε =
c ^ (p - 1) * fracPLaplacianTrunc s p u x ε` for `1 < p` and `0 ≤ c`. -/
theorem fracPLaplacianTrunc_smul_of_nonneg {s p c : ℝ} (hp : 1 < p) (hc : 0 ≤ c)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (ε : ℝ) :
    fracPLaplacianTrunc s p (fun y ↦ c * u y) x ε =
      c ^ (p - 1) * fracPLaplacianTrunc s p u x ε := by
  simp only [fracPLaplacianTrunc_def]
  have hpt : (fun y : EuclideanSpace ℝ (Fin n) ↦
      porosityPhi (p - 1) (c * u x - c * u y) / ‖x - y‖ ^ ((n : ℝ) + s * p)) =
      fun y ↦ c ^ (p - 1) * (porosityPhi (p - 1) (u x - u y) / ‖x - y‖ ^ ((n : ℝ) + s * p)) := by
    ext y; rw [← mul_sub, porosityPhi_smul_of_nonneg hp hc, mul_div_assoc]
  rw [hpt, integral_const_mul]

/-- Scaling homogeneity for `HasFracPLaplacianPV` (`1 < p`, `0 ≤ c`). -/
theorem HasFracPLaplacianPV.smul_of_nonneg {s p c v : ℝ} (hp : 1 < p) (hc : 0 ≤ c)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : HasFracPLaplacianPV s p u x v) :
    HasFracPLaplacianPV s p (fun y ↦ c * u y) x (c ^ (p - 1) * v) := by
  rw [hasFracPLaplacianPV_iff, show fracPLaplacianTrunc s p (fun y ↦ c * u y) x =
      fun ε ↦ c ^ (p - 1) * fracPLaplacianTrunc s p u x ε from
    funext (fracPLaplacianTrunc_smul_of_nonneg hp hc u x)]
  exact hu.const_mul (c ^ (p - 1))

/-- Positive $(p - 1)$-homogeneity of `fracPLaplacian` when the principal value exists (`1 < p`,
`0 ≤ c`). -/
theorem fracPLaplacian_smul_of_nonneg {C s p c : ℝ} (hp : 1 < p) (hc : 0 ≤ c)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : HasFracPLaplacianPV s p u x (fracPLaplacianPV s p u x)) :
    fracPLaplacian C s p (fun y ↦ c * u y) x = c ^ (p - 1) * fracPLaplacian C s p u x := by
  rw [fracPLaplacian_def, fracPLaplacian_def, ← (hu.smul_of_nonneg hp hc).eq_fracPLaplacianPV]
  ring

/-- Unconditional isometry invariance of `fracPLaplacianTrunc`. -/
theorem fracPLaplacianTrunc_comp_isometryEquiv (s p : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (Φ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (ε : ℝ) :
    fracPLaplacianTrunc s p (u ∘ Φ) x ε = fracPLaplacianTrunc s p u (Φ x) ε := by
  rw [fracPLaplacianTrunc_def, fracPLaplacianTrunc_def]
  have hpre : Φ ⁻¹' (Metric.ball (Φ x) ε)ᶜ = (Metric.ball x ε)ᶜ := by ext y; simp [Metric.mem_ball]
  let g : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun z ↦ porosityPhi (p - 1) (u (Φ x) - u z) / ‖Φ x - z‖ ^ ((n : ℝ) + s * p)
  have hfn : (fun y : EuclideanSpace ℝ (Fin n) ↦
      porosityPhi (p - 1) ((u ∘ Φ) x - (u ∘ Φ) y) / ‖x - y‖ ^ ((n : ℝ) + s * p)) =
      fun y ↦ g (Φ y) := by
    ext y; simp only [g, Function.comp_apply, ← dist_eq_norm x y, ← dist_eq_norm (Φ x) (Φ y),
      Φ.dist_eq]
  rw [hfn, ← hpre]
  simpa only [IsometryEquiv.coeFn_toRealAffineIsometryEquiv] using
    Φ.toRealAffineIsometryEquiv.measurePreserving.setIntegral_preimage_emb
      Φ.toHomeomorph.measurableEmbedding g (Metric.ball (Φ x) ε)ᶜ

/-- Unconditional isometry invariance of `HasFracPLaplacianPV`. -/
theorem hasFracPLaplacianPV_comp_isometryEquiv (s p : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (Φ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (v : ℝ) :
    HasFracPLaplacianPV s p (u ∘ Φ) x v ↔ HasFracPLaplacianPV s p u (Φ x) v := by
  rw [hasFracPLaplacianPV_iff, hasFracPLaplacianPV_iff,
    show fracPLaplacianTrunc s p (u ∘ Φ) x = fracPLaplacianTrunc s p u (Φ x) from
      funext (fracPLaplacianTrunc_comp_isometryEquiv s p u Φ x)]

/-- Unconditional isometry invariance of `fracPLaplacianPV`. -/
theorem fracPLaplacianPV_comp_isometryEquiv (s p : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (Φ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    fracPLaplacianPV s p (u ∘ Φ) x = fracPLaplacianPV s p u (Φ x) := by
  rw [fracPLaplacianPV_def, fracPLaplacianPV_def,
    show fracPLaplacianTrunc s p (u ∘ Φ) x = fracPLaplacianTrunc s p u (Φ x) from
      funext (fracPLaplacianTrunc_comp_isometryEquiv s p u Φ x)]

/-- Unconditional isometry invariance of `fracPLaplacian`. -/
theorem fracPLaplacian_comp_isometryEquiv (C s p : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (Φ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    fracPLaplacian C s p (u ∘ Φ) x = fracPLaplacian C s p u (Φ x) := by
  rw [fracPLaplacian_def, fracPLaplacian_def, fracPLaplacianPV_comp_isometryEquiv]

/-- Invariance of `fracPLaplacian` under coordinate-0 hyperplane reflection. -/
theorem fracPLaplacian_comp_planeReflect [NeZero n] (C s p lam : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    fracPLaplacian C s p (reflectedFun lam u) x = fracPLaplacian C s p u (planeReflect lam x) :=
  fracPLaplacian_comp_isometryEquiv C s p u (planeReflectIsometryEquiv lam) x

/-- Invariance of `fracPLaplacian` under unit-direction reflection. -/
theorem fracPLaplacian_comp_dirReflect (C s p : ℝ) {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (lam : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    fracPLaplacian C s p (fun y ↦ u (dirReflect e lam y)) x =
      fracPLaplacian C s p u (dirReflect e lam x) :=
  fracPLaplacian_comp_isometryEquiv C s p u (dirReflectIsometryEquiv he lam) x

/-- Truncated fractional $p$-Laplacian of a constant function vanishes identically. -/
theorem fracPLaplacianTrunc_const (s p c : ℝ) (x : EuclideanSpace ℝ (Fin n)) (ε : ℝ) :
    fracPLaplacianTrunc s p (fun _ ↦ c) x ε = 0 := by simp [fracPLaplacianTrunc_def]

/-- The Cauchy principal value fractional $p$-Laplacian of a constant function converges to `0`. -/
theorem hasFracPLaplacianPV_const (s p c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasFracPLaplacianPV s p (fun _ ↦ c) x 0 := by
  rw [hasFracPLaplacianPV_iff,
    show fracPLaplacianTrunc s p (fun _ ↦ c) x = fun _ ↦ (0 : ℝ) from
      funext (fracPLaplacianTrunc_const s p c x)]
  exact tendsto_const_nhds

/-- The fractional $p$-Laplacian of any constant function vanishes identically. -/
theorem fracPLaplacian_const (C s p c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    fracPLaplacian C s p (fun _ ↦ c) x = 0 := by
  rw [fracPLaplacian_def, ← (hasFracPLaplacianPV_const s p c x).eq_fracPLaplacianPV, mul_zero]

/-! ### Non-vacuity and sharpness witnesses -/

/-- Positive non-vacuity witness: `x ↦ (1 + ‖x‖ ^ 2)⁻¹` belongs to
`IsLocallyC11 Set.univ ∩ MemFracPTail s p` and is nonconstant (`n ≥ 1`, `0 < s`, `1 ≤ p`). -/
theorem exists_isLocallyC11_memFracPTail_nonconst [NeZero n] {s p : ℝ} (hs : 0 < s) (hp : 1 ≤ p) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      IsLocallyC11 Set.univ u ∧ MemFracPTail s p u ∧ ∃ x y, u x ≠ u y := by
  let u : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (1 + ‖x‖ ^ 2)⁻¹
  have hu_c2 : ContDiff ℝ 2 u :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).inv fun x ↦ by positivity
  have hu_tail : MemFracPTail s p u := memFracPTail_of_bounded hs hp
    hu_c2.continuous.aestronglyMeasurable
    (.of_forall fun y ↦ by
      rw [abs_of_nonneg (inv_nonneg.mpr (by positivity))]
      exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _)))
  refine ⟨u, isLocallyC11_of_contDiff isOpen_univ hu_c2, hu_tail, 0, EuclideanSpace.single 0 1, ?_⟩
  have h1 : ‖EuclideanSpace.single (0 : Fin n) (1 : ℝ)‖ = 1 := by
    simp [EuclideanSpace.single, PiLp.norm_single]
  have h0 : u 0 = 1 := by simp [u]
  have hu1 : u (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) = 2⁻¹ := by
    simp only [u, h1, one_pow]; norm_num
  rw [h0, hu1]; norm_num

/-- Sharpness witness for `MemFracPTail s p`: on `EuclideanSpace ℝ (Fin n)` (`n ≥ 1`, `0 ≤ s`,
`1 < p`), `y ↦ 1 + ‖y‖ ^ ((n + s * p) / (p - 1))` is continuous yet outside `MemFracPTail s p`. -/
theorem exists_not_memFracPTail [NeZero n] {s p : ℝ} (hs : 0 ≤ s) (hp : 1 < p) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ, Continuous u ∧ ¬ MemFracPTail s p u := by
  let α : ℝ := (n : ℝ) + s * p
  let β : ℝ := α / (p - 1)
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hβ_nn : 0 ≤ β := div_nonneg (add_nonneg (Nat.cast_nonneg n) (mul_nonneg hs (by linarith)))
    hp1.le
  let u : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ 1 + ‖y‖ ^ β
  refine ⟨u, continuous_const.add (continuous_norm.rpow_const fun _ ↦ Or.inr hβ_nn),
    fun ⟨_, hint⟩ ↦ ?_⟩
  have hlow : ∀ y : EuclideanSpace ℝ (Fin n),
      (1 / 2 : ℝ) ≤ |u y| ^ (p - 1) / (1 + ‖y‖ ^ α) := fun y ↦ by
    have huy_nn : 0 ≤ u y := by positivity
    have h1 : 1 ≤ |u y| ^ (p - 1) := by
      rw [abs_of_nonneg huy_nn]
      exact Real.one_le_rpow (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg y) _)) hp1.le
    have h2 : ‖y‖ ^ α ≤ |u y| ^ (p - 1) := by
      rw [abs_of_nonneg huy_nn]
      calc ‖y‖ ^ α = (‖y‖ ^ β) ^ (p - 1) := by
            rw [← Real.rpow_mul (norm_nonneg y), div_mul_cancel₀ _ hp1.ne']
        _ ≤ (1 + ‖y‖ ^ β) ^ (p - 1) := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg y) _)
            (le_add_of_nonneg_left zero_le_one) hp1.le
    rw [le_div_iff₀ (by positivity)]; linarith
  have hconst_int : Integrable (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ)) volume :=
    hint.mono' aestronglyMeasurable_const (.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      simpa only [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (by positivity)), α] using hlow y)
  rw [integrable_const_iff] at hconst_int
  rcases hconst_int with hzero | hfin
  · norm_num at hzero
  · have huniv : (volume (Set.univ : Set (EuclideanSpace ℝ (Fin n)))) = ⊤ :=
      MeasureTheory.measure_univ_of_isAddLeftInvariant volume
    exact lt_irrefl ⊤ (huniv ▸ hfin.measure_univ_lt_top)

end FractionalPLaplacian

end TauCeti.PDE

end
end
