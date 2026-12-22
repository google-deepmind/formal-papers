module

public import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
public import PaperLib.Geometry.Convex.MixedVolume.MixedDiscriminant
public import PaperLib.Geometry.Convex.MixedVolume.SupportCalculus

import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.LinearAlgebra.PID
import TauCeti.Analysis.MvPolynomial.Jacobian

/-!
# Tangential Hessian Trace and Spherical Harmonic Eigenvalue Calculus

This module develops the tangential Hessian trace, mixed-discriminant trace specialization, and
spherical-harmonic eigenvalue and linear-form characterization calculus on the unit sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1`.

Given a homogeneous polynomial `p : MvPolynomial (Fin n) ℝ` of degree `d`, its positively
`1`-homogeneous extension `MvPolynomial.homogPolyExt d p` equals `‖x‖ ^ (1 - d) * eval x p` away
from `0`. When `p` is harmonic (`MvPolynomial.laplacian p = 0`), the trace of the tangential
Hessian of `homogPolyExt d p` at `u ∈ S^{n-1}` equals `((n - 1) - d (d + n - 2)) * sphereEval p u`,
yielding the exact mixed-discriminant eigenvalue `(1 - d (d + n - 2) / (n - 1)) * sphereEval p u`
against `n - 2` copies of the identity and the `L²(S^{n-1})` characterization of linear forms via
orthogonality to spherical harmonics of degree `d ≠ 1`.

## Main declarations

- `LinearMap.mixedDiscriminant_if_zero_id`: endomorphism trace specialization
  `mixedDiscriminant (fun j ↦ if j.1 = 0 then T else LinearMap.id) =
    (1 / finrank ℝ W) * trace ℝ W T` when `1 ≤ finrank ℝ W`.
- `ConvexBody.trace_tangentialHessian_eq_sum_inner`: trace of `tangentialHessian F u` on
  `(ℝ ∙ u)ᗮ` equals the full Euclidean Hessian trace
  `∑ i : Fin n, ⟪fderiv ℝ (gradient F) u (single i 1), single i 1⟫`.
- `MvPolynomial.homogPolyExt`: positively `1`-homogeneous extension of a degree-`d` polynomial on
  `EuclideanSpace ℝ (Fin n)`, with `homogPolyExt_sphere`, `homogPolyExt_smul_of_nonneg`, and
  `contDiffOn_homogPolyExt`.
- `MvPolynomial.trace_tangentialHessian_homogPolyExt`: harmonic eigenvalue identity for the trace
  of `tangentialHessian (homogPolyExt d p) u` on `(ℝ ∙ u)ᗮ`.
- `MvPolynomial.mixedDiscriminant_tangentialHessian_homogPolyExt`: mixed-discriminant eigenvalue
  identity for `tangentialHessian (homogPolyExt d p) u` against identity endomorphisms (`2 ≤ n`).
- `MvPolynomial.mem_sphericalHarmonicSubmodule_one_of_integral_mul_eq_zero`,
  `MvPolynomial.exists_inner_eq_of_integral_mul_sphericalHarmonic_eq_zero`: `L²(S^{n-1})`
  orthogonality against `sphericalHarmonicSubmodule (Fin n) d` for `d ≠ 1` characterizes degree-`1`
  linear forms `u ↦ ⟪x, u⟫`.
- `MvPolynomial.trace_tangentialHessian_homogPolyExt_sub_sq_fin_two`: concrete witness on `Fin 2`
  evaluating the tangential Hessian trace for `X 0 ^ 2 - X 1 ^ 2` to `-3 * sphereEval p u`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ContDiff Gradient RealInnerProductSpace

/-! ### Section 1: Endomorphism trace specialization of `LinearMap.mixedDiscriminant` -/

namespace LinearMap

/-- Replacing slot `0` of the identity endomorphism tuple on a finite-dimensional real vector space
`W` of dimension `1 ≤ finrank ℝ W` by `T` gives `(1 / finrank ℝ W) * LinearMap.trace ℝ W T`. -/
theorem mixedDiscriminant_if_zero_id {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (hm : 1 ≤ Module.finrank ℝ W) (T : W →ₗ[ℝ] W) :
    LinearMap.mixedDiscriminant
        (fun j : Fin (Module.finrank ℝ W) ↦ if j.val = 0 then T else LinearMap.id) =
      (1 / (Module.finrank ℝ W : ℝ)) * LinearMap.trace ℝ W T := by
  let j₀ : Fin (Module.finrank ℝ W) := ⟨0, hm⟩
  have hfun : (fun j : Fin (Module.finrank ℝ W) ↦ if j.val = 0 then T else LinearMap.id) =
      Function.update (fun _ : Fin (Module.finrank ℝ W) ↦ (LinearMap.id : W →ₗ[ℝ] W)) j₀ T := by
    funext j
    by_cases hj : j = j₀
    · subst hj; simp [j₀]
    · have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
      simp [hj, hj0]
  rw [hfun, LinearMap.mixedDiscriminant_update_id]

end LinearMap

/-! ### Section 2: Trace of `tangentialHessian` vs Euclidean Hessian trace -/

namespace ConvexBody

private lemma sphere_val_ne_zero {E : Type*} [NormedAddCommGroup E] (u : Metric.sphere (0 : E) 1) :
    (u : E) ≠ 0 := fun h0 ↦ by
  have := norm_eq_of_mem_sphere u; rw [h0, norm_zero] at this; norm_num at this

/-- For a positively `1`-homogeneous `C²` function `F` on `(EuclideanSpace ℝ (Fin n)) \ {0}`, the
trace of `tangentialHessian F u` on `(ℝ ∙ u)ᗮ` at any unit vector `u` equals the full Euclidean
Hessian trace `∑ i : Fin n, ⟪fderiv ℝ (gradient F) u (single i 1), single i 1⟫`. -/
theorem trace_tangentialHessian_eq_sum_inner {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF_diff : ContDiffOn ℝ 2 F ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))))
    (hF_hom : ∀ x (c : ℝ), 0 ≤ c → F (c • x) = c * F x)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    LinearMap.trace ℝ (ℝ ∙ (u : EuclideanSpace ℝ (Fin n)))ᗮ
        (tangentialHessian F (u : EuclideanSpace ℝ (Fin n))) =
      ∑ i : Fin n,
        ⟪fderiv ℝ (gradient F) (u : EuclideanSpace ℝ (Fin n)) (EuclideanSpace.single i 1),
          EuclideanSpace.single i 1⟫ := by
  have hu : (u : EuclideanSpace ℝ (Fin n)) ≠ 0 := sphere_val_ne_zero u
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := (ℝ ∙ (u : EuclideanSpace ℝ (Fin n)))ᗮ
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (fderiv ℝ (gradient F) (u : EuclideanSpace ℝ (Fin n))).toLinearMap
  have hmem : ∀ x, L x ∈ W := fun x ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    change ⟪(u : EuclideanSpace ℝ (Fin n)),
      fderiv ℝ (gradient F) (u : EuclideanSpace ℝ (Fin n)) x⟫ = 0
    rw [← inner_fderiv_gradient_symm hF_diff hu, fderiv_gradient_self hF_diff hF_hom hu,
      inner_zero_left]
  have hrest : tangentialHessian F (u : EuclideanSpace ℝ (Fin n)) =
      L.restrict (fun x _ ↦ hmem x) :=
    LinearMap.ext fun v ↦ Subtype.ext (coe_tangentialHessian_eq hF_diff hF_hom hu v)
  rw [hrest, LinearMap.trace_restrict_eq_of_forall_mem W L hmem,
    LinearMap.trace_eq_sum_inner L (EuclideanSpace.basisFun (Fin n) ℝ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.basisFun_apply, real_inner_comm]
  rfl

end ConvexBody

/-! ### Section 3: Positively `1`-homogeneous extension and harmonic eigenvalue identity -/

namespace MvPolynomial

section HomogPolyExt

/-- The positively `1`-homogeneous extension to `EuclideanSpace ℝ (Fin n)` of a degree-`d`
polynomial `p : MvPolynomial (Fin n) ℝ`, given by `0` at the origin and
`‖x‖ ^ (1 - (d : ℤ)) * eval (fun i ↦ x i) p` for `x ≠ 0`. -/
def homogPolyExt {n : ℕ} (d : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if x = 0 then 0 else ‖x‖ ^ (1 - (d : ℤ)) * eval (fun i ↦ x i) p

/-- Definitional unfolding of `MvPolynomial.homogPolyExt`. -/
theorem homogPolyExt_def {n : ℕ} (d : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    homogPolyExt d p x = if x = 0 then 0 else ‖x‖ ^ (1 - (d : ℤ)) * eval (fun i ↦ x i) p := (rfl)

@[simp, grind =]
theorem homogPolyExt_zero {n : ℕ} (d : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    homogPolyExt d p (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [homogPolyExt_def]

theorem homogPolyExt_of_ne_zero {n : ℕ} (d : ℕ) (p : MvPolynomial (Fin n) ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    homogPolyExt d p x = ‖x‖ ^ (1 - (d : ℤ)) * eval (fun i ↦ x i) p := by
  simp [homogPolyExt_def, hx]

@[simp, grind =]
theorem homogPolyExt_sphere {n : ℕ} (d : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    homogPolyExt d p (u : EuclideanSpace ℝ (Fin n)) = sphereEval p u := by
  have hu_norm : ‖(u : EuclideanSpace ℝ (Fin n))‖ = 1 := norm_eq_of_mem_sphere u
  have hu_ne : (u : EuclideanSpace ℝ (Fin n)) ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
  rw [homogPolyExt_of_ne_zero d p hu_ne, hu_norm, one_zpow, one_mul, sphereEval_apply]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]

@[simp, grind =]
theorem homogPolyExt_add {n : ℕ} (d : ℕ) (p q : MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    homogPolyExt d (p + q) x = homogPolyExt d p x + homogPolyExt d q x := by
  by_cases hx : x = 0 <;> simp [homogPolyExt_def, hx, mul_add]

@[simp, grind =]
theorem homogPolyExt_const_mul {n : ℕ} (d : ℕ) (c : ℝ) (p : MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    homogPolyExt d (C c * p) x = c * homogPolyExt d p x := by
  by_cases hx : x = 0 <;> simp [homogPolyExt_def, hx, mul_left_comm]

/-- If `p` is homogeneous of degree `d`, then `homogPolyExt d p` is positively `1`-homogeneous. -/
theorem homogPolyExt_smul_of_nonneg {n : ℕ} {d : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous d) (x : EuclideanSpace ℝ (Fin n)) {c : ℝ} (hc : 0 ≤ c) :
    homogPolyExt d p (c • x) = c * homogPolyExt d p x := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · by_cases hx : x = 0
    · simp [hx]
    · have hcx : c • x ≠ 0 := smul_ne_zero hc_pos.ne' hx
      have hcoord : (fun i ↦ (c • x) i) = c • fun i ↦ x i := rfl
      rw [homogPolyExt_of_ne_zero d p hcx, homogPolyExt_of_ne_zero d p hx, hcoord, hp.eval_smul,
        norm_smul, Real.norm_of_nonneg hc, mul_zpow]
      have hpow : c ^ (1 - (d : ℤ)) * c ^ d = c := by
        rw [← zpow_natCast c d, ← zpow_add₀ hc_pos.ne', sub_add_cancel, zpow_one]
      calc (c ^ (1 - (d : ℤ)) * ‖x‖ ^ (1 - (d : ℤ))) * (c ^ d * eval (fun i ↦ x i) p)
          = (c ^ (1 - (d : ℤ)) * c ^ d) * (‖x‖ ^ (1 - (d : ℤ)) * eval (fun i ↦ x i) p) := by ring
        _ = c * (‖x‖ ^ (1 - (d : ℤ)) * eval (fun i ↦ x i) p) := by rw [hpow]

private lemma contDiffAt_norm_zpow {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0)
    (m : ℤ) {k : WithTop ℕ∞} :
    ContDiffAt ℝ k (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ m) x := by
  have hn : ContDiffAt ℝ k (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) x := contDiffAt_norm ℝ hx
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  cases m with
  | ofNat a => simpa using hn.pow a
  | negSucc a =>
    have hinv : ContDiffAt ℝ k (fun y : EuclideanSpace ℝ (Fin n) ↦ (‖y‖ ^ (a + 1))⁻¹) x :=
      (hn.pow (a + 1)).inv (pow_ne_zero _ hnx)
    simpa only [zpow_negSucc] using hinv

private lemma contDiff_eval_fin {n : ℕ} (q : MvPolynomial (Fin n) ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun x : EuclideanSpace ℝ (Fin n) ↦ eval (fun i ↦ x i) q) :=
  (AnalyticOnNhd.eval_continuousLinearMap
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap q).contDiff

/-- For any `d : ℕ`, `p : MvPolynomial (Fin n) ℝ`, and smoothness order `k`, `homogPolyExt d p` is
`ContDiffOn ℝ k` away from the origin. -/
theorem contDiffOn_homogPolyExt {n : ℕ} (d : ℕ) (p : MvPolynomial (Fin n) ℝ)
    {k : WithTop ℕ∞} :
    ContDiffOn ℝ k (homogPolyExt d p) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) := by
  have hsm : ContDiffOn ℝ k
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ (1 - (d : ℤ)) * eval (fun i ↦ x i) p)
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) := fun x hx ↦
    ((contDiffAt_norm_zpow hx (1 - (d : ℤ))).mul
      (contDiff_eval_fin p).contDiffAt).contDiffWithinAt
  exact hsm.congr fun x hx ↦ homogPolyExt_of_ne_zero d p hx

private lemma hasFDerivAt_norm_fin {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hcomp := (Real.hasDerivAt_sqrt (pow_pos hpos 2).ne').comp_hasFDerivAt x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  change HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.sqrt (‖y‖ ^ 2)) _ x at hcomp
  rw [show (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.sqrt (‖y‖ ^ 2)) = fun y ↦ ‖y‖ from
    funext fun y ↦ Real.sqrt_sq (norm_nonneg y), Real.sqrt_sq hpos.le] at hcomp
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp [hpos.ne']

private lemma hasFDerivAt_norm_zpow {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0)
    (m : ℤ) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ m)
      (((m : ℝ) * ‖x‖ ^ (m - 2)) • innerSL ℝ x) x := by
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hcomp := (hasDerivAt_zpow m ‖x‖ (.inl hnx)).comp_hasFDerivAt x (hasFDerivAt_norm_fin hx)
  change HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ m) _ x at hcomp
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  change (m : ℝ) * ‖x‖ ^ (m - 1) * (‖x‖⁻¹ * ⟪x, v⟫) = (m : ℝ) * ‖x‖ ^ (m - 2) * ⟪x, v⟫
  have hz : ‖x‖ ^ (m - 1) * ‖x‖⁻¹ = ‖x‖ ^ (m - 2) := by
    rw [← zpow_neg_one, ← zpow_add₀ hnx]; congr 1; omega
  calc (m : ℝ) * ‖x‖ ^ (m - 1) * (‖x‖⁻¹ * ⟪x, v⟫)
      = (m : ℝ) * (‖x‖ ^ (m - 1) * ‖x‖⁻¹) * ⟪x, v⟫ := by ring
    _ = (m : ℝ) * ‖x‖ ^ (m - 2) * ⟪x, v⟫ := by rw [hz]

private lemma hasFDerivAt_eval_euclidean_inner {n : ℕ} (q : MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ eval (fun j ↦ y j) q)
      (∑ j : Fin n, eval (fun k ↦ x k) (pderiv j q) •
        innerSL ℝ (EuclideanSpace.single j (1 : ℝ))) x := by
  have hd : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ eval (fun j ↦ y j) q) x :=
    (contDiff_eval_fin (k := 1) q).differentiable one_ne_zero x
  refine hd.hasFDerivAt.congr_fderiv ?_
  ext v
  rw [fderiv_eval_euclidean_apply]
  simp [EuclideanSpace.inner_single_left]

private lemma gradient_homogPolyExt_of_ne_zero {n : ℕ} (d : ℕ) (p : MvPolynomial (Fin n) ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    gradient (homogPolyExt d p) x =
      (((1 - (d : ℤ) : ℤ) : ℝ) * ‖x‖ ^ ((1 - (d : ℤ)) - 2) * eval (fun k ↦ x k) p) • x +
        ‖x‖ ^ (1 - (d : ℤ)) • ∑ j : Fin n,
          eval (fun k ↦ x k) (pderiv j p) • EuclideanSpace.single j (1 : ℝ) := by
  set m : ℤ := 1 - (d : ℤ)
  set gradVec : EuclideanSpace ℝ (Fin n) :=
    ((m : ℝ) * ‖x‖ ^ (m - 2) * eval (fun k ↦ x k) p) • x +
      ‖x‖ ^ m • ∑ j : Fin n,
        eval (fun k ↦ x k) (pderiv j p) • EuclideanSpace.single j (1 : ℝ)
  have hev : homogPolyExt d p =ᶠ[𝓝 x]
      fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ m * eval (fun k ↦ y k) p := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hx] with y hy
    exact homogPolyExt_of_ne_zero d p hy
  have hprod := ((hasFDerivAt_norm_zpow hx m).mul
    (hasFDerivAt_eval_euclidean_inner p x)).congr_of_eventuallyEq hev
  have hdual : HasFDerivAt (homogPolyExt d p) (InnerProductSpace.toDual ℝ _ gradVec) x := by
    refine hprod.congr_fderiv ?_
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, gradVec, inner_add_left, real_inner_smul_left,
      sum_inner, EuclideanSpace.inner_single_left, add_apply, smul_apply, sum_apply,
      innerSL_apply_apply, smul_eq_mul, map_one, one_mul, Finset.mul_sum]
    ring
  exact (hasGradientAt_iff_hasFDerivAt.mpr hdual).gradient

private lemma inner_gradient_homogPolyExt_single {n : ℕ} (d : ℕ) (p : MvPolynomial (Fin n) ℝ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) (i : Fin n) :
    let m : ℤ := 1 - (d : ℤ)
    ⟪gradient (homogPolyExt d p) y, EuclideanSpace.single i 1⟫ =
      ((m : ℝ) * ‖y‖ ^ (m - 2) * eval (fun k ↦ y k) p) * y i +
        ‖y‖ ^ m * eval (fun k ↦ y k) (pderiv i p) := by
  intro m
  rw [gradient_homogPolyExt_of_ne_zero d p hy]
  have hsum : ⟪∑ j : Fin n, eval (fun k ↦ y k) (pderiv j p) • EuclideanSpace.single j (1 : ℝ),
      EuclideanSpace.single i (1 : ℝ)⟫ = eval (fun k ↦ y k) (pderiv i p) := by
    rw [sum_inner, Finset.sum_eq_single i]
    · rw [real_inner_smul_left, EuclideanSpace.inner_single_left, PiLp.single_apply]
      simp
    · intro j _ hj
      rw [real_inner_smul_left, EuclideanSpace.inner_single_left, PiLp.single_apply]
      simp [hj]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hsum,
    EuclideanSpace.inner_single_right]
  simp [m]

private lemma fderiv_gradient_homogPolyExt_single_inner {n : ℕ} (d : ℕ)
    (p : MvPolynomial (Fin n) ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (i : Fin n) :
    let m : ℤ := 1 - (d : ℤ)
    ⟪fderiv ℝ (gradient (homogPolyExt d p)) x (EuclideanSpace.single i 1),
        EuclideanSpace.single i 1⟫ =
      ((m : ℝ) * (((m - 2 : ℤ) : ℝ)) * ‖x‖ ^ (m - 4) * x i ^ 2 +
          (m : ℝ) * ‖x‖ ^ (m - 2)) * eval (fun k ↦ x k) p +
        2 * (m : ℝ) * ‖x‖ ^ (m - 2) * (x i * eval (fun k ↦ x k) (pderiv i p)) +
        ‖x‖ ^ m * eval (fun k ↦ x k) (pderiv i (pderiv i p)) := by
  intro m
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    ((m : ℝ) * ‖y‖ ^ (m - 2) * eval (fun k ↦ y k) p) * y i +
      ‖y‖ ^ m * eval (fun k ↦ y k) (pderiv i p)
  have hev : (fun y ↦ ⟪gradient (homogPolyExt d p) y, EuclideanSpace.single i 1⟫) =ᶠ[𝓝 x] g := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hx] with y hy
    exact inner_gradient_homogPolyExt_single d p hy i
  have hgrad_diff : DifferentiableAt ℝ (gradient (homogPolyExt d p)) x :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearEquiv
      |>.differentiableAt).comp x
      ((((contDiffOn_homogPolyExt (k := 2) d p).contDiffAt
        (isClosed_singleton.isOpen_compl.mem_nhds hx)).fderiv_right le_rfl).differentiableAt
        one_ne_zero)
  have hcomp : HasFDerivAt (fun y ↦ ⟪gradient (homogPolyExt d p) y, EuclideanSpace.single i 1⟫)
      ((innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).comp
        (fderiv ℝ (gradient (homogPolyExt d p)) x)) x := by
    have h := (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt.comp x
      hgrad_diff.hasFDerivAt
    convert h using 1
    ext y; simp [real_inner_comm]
  have hd1 := ((hasFDerivAt_norm_zpow hx (m - 2)).const_mul (m : ℝ)).mul
    (hasFDerivAt_eval_euclidean_inner p x)
  have hd_yi : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y i)
      (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) x := by
    have h := hasFDerivAt_eval_euclidean_inner (X i : MvPolynomial (Fin n) ℝ) x
    convert h using 1
    · ext y; simp
    · ext v; simp [EuclideanSpace.inner_single_left, Pi.single_apply]
  have hg_fderiv : HasFDerivAt g _ x := (hd1.mul hd_yi).add
    ((hasFDerivAt_norm_zpow hx m).mul (hasFDerivAt_eval_euclidean_inner (pderiv i p) x))
  have hfd := (hcomp.congr_of_eventuallyEq hev.symm).unique hg_fderiv
  have happ := DFunLike.congr_fun hfd (EuclideanSpace.single i 1)
  have hlhs : ⟪fderiv ℝ (gradient (homogPolyExt d p)) x (EuclideanSpace.single i 1),
      EuclideanSpace.single i 1⟫ =
      ((innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).comp
        (fderiv ℝ (gradient (homogPolyExt d p)) x)) (EuclideanSpace.single i 1) := by
    simp [real_inner_comm]
  rw [hlhs, happ]
  simp only [add_apply, smul_apply, sum_apply, innerSL_apply_apply,
    EuclideanSpace.inner_single_right, PiLp.single_apply, starRingEnd_apply, star_trivial,
    ↓reduceIte, mul_one, one_mul, Pi.mul_apply, smul_eq_mul]
  have hsum1 : (∑ j : Fin n, eval (fun k ↦ x k) (pderiv j p) * if i = j then 1 else 0) =
      eval (fun k ↦ x k) (pderiv i p) := by
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm])
      (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
    simp
  have hsum2 : (∑ j : Fin n, eval (fun k ↦ x k) (pderiv j (pderiv i p)) *
      if i = j then 1 else 0) = eval (fun k ↦ x k) (pderiv i (pderiv i p)) := by
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm])
      (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
    simp
  rw [hsum1, hsum2]
  have hm4 : m - 2 - 2 = m - 4 := by omega
  rw [hm4]
  ring

/-- **Harmonic tangential Hessian trace identity**: for a harmonic homogeneous polynomial
`p ∈ harmonicSubmodule (Fin n) ℝ d` and any unit vector `u ∈ S^{n-1}`, the trace of the tangential
Hessian of `homogPolyExt d p` at `u` equals `(((n : ℝ) - 1) - d * (d + n - 2)) * sphereEval p u`. -/
theorem trace_tangentialHessian_homogPolyExt {n d : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p ∈ harmonicSubmodule (Fin n) ℝ d)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    LinearMap.trace ℝ (ℝ ∙ (u : EuclideanSpace ℝ (Fin n)))ᗮ
        (ConvexBody.tangentialHessian (homogPolyExt d p) (u : EuclideanSpace ℝ (Fin n))) =
      (((n : ℝ) - 1) - (d : ℝ) * ((d : ℝ) + (n : ℝ) - 2)) * sphereEval p u := by
  obtain ⟨hp_hom, hp_lap⟩ := mem_harmonicSubmodule_iff.mp hp
  have hu_norm : ‖(u : EuclideanSpace ℝ (Fin n))‖ = 1 := norm_eq_of_mem_sphere u
  have hu_ne : (u : EuclideanSpace ℝ (Fin n)) ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
  rw [ConvexBody.trace_tangentialHessian_eq_sum_inner (contDiffOn_homogPolyExt d p)
    (fun x _ hc ↦ homogPolyExt_smul_of_nonneg hp_hom x hc) u]
  have hterm (i : Fin n) :
      ⟪fderiv ℝ (gradient (homogPolyExt d p)) (u : EuclideanSpace ℝ (Fin n))
          (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫ =
        (((1 - (d : ℝ)) * (-1 - (d : ℝ)) * (u : EuclideanSpace ℝ (Fin n)) i ^ 2 +
            (1 - (d : ℝ))) * eval (fun k ↦ (u : EuclideanSpace ℝ (Fin n)) k) p +
          2 * (1 - (d : ℝ)) *
            ((u : EuclideanSpace ℝ (Fin n)) i *
              eval (fun k ↦ (u : EuclideanSpace ℝ (Fin n)) k) (pderiv i p)) +
          eval (fun k ↦ (u : EuclideanSpace ℝ (Fin n)) k) (pderiv i (pderiv i p))) := by
    rw [fderiv_gradient_homogPolyExt_single_inner d p hu_ne i, hu_norm]
    simp only [one_zpow, mul_one, one_mul, Int.cast_sub, Int.cast_one, Int.cast_natCast,
      Int.cast_ofNat]
    ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have hnorm_sq : ∑ i : Fin n, (u : EuclideanSpace ℝ (Fin n)) i ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hu_norm, one_pow]
  have heuler : ∑ i : Fin n, (u : EuclideanSpace ℝ (Fin n)) i *
        eval (fun k ↦ (u : EuclideanSpace ℝ (Fin n)) k) (pderiv i p) =
      (d : ℝ) * eval (fun k ↦ (u : EuclideanSpace ℝ (Fin n)) k) p := by
    have h := congrArg (eval fun k ↦ (u : EuclideanSpace ℝ (Fin n)) k) hp_hom.sum_X_mul_pderiv
    simpa [map_sum, nsmul_eq_mul] using h
  have hlap0 : ∑ i : Fin n,
      eval (fun k ↦ (u : EuclideanSpace ℝ (Fin n)) k) (pderiv i (pderiv i p)) = 0 := by
    have h := congrArg (eval fun k ↦ (u : EuclideanSpace ℝ (Fin n)) k) hp_lap
    rwa [laplacian_apply, map_sum, map_zero] at h
  have hsum1 : ∑ i : Fin n,
        ((1 - (d : ℝ)) * (-1 - (d : ℝ)) * (u : EuclideanSpace ℝ (Fin n)) i ^ 2 + (1 - (d : ℝ))) *
          eval (fun k ↦ (u : EuclideanSpace ℝ (Fin n)) k) p =
      ((1 - (d : ℝ)) * (-1 - (d : ℝ)) + (n : ℝ) * (1 - (d : ℝ))) *
        eval (fun k ↦ (u : EuclideanSpace ℝ (Fin n)) k) p := by
    rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hnorm_sq, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [hsum1, ← Finset.mul_sum, heuler, hlap0, add_zero, sphereEval_apply]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  ring

/-- **Mixed-discriminant eigenvalue identity for spherical harmonics**: for `2 ≤ n`,
`p ∈ harmonicSubmodule (Fin n) ℝ d`, and `u ∈ S^{n-1}`, the mixed discriminant on `(ℝ ∙ u)ᗮ` with
`tangentialHessian (homogPolyExt d p) u` in slot `0` and `LinearMap.id` in the remaining `n - 2`
slots equals `(1 - d * (d + n - 2) / (n - 1)) * sphereEval p u`. -/
theorem mixedDiscriminant_tangentialHessian_homogPolyExt {n d : ℕ} (hn : 2 ≤ n)
    {p : MvPolynomial (Fin n) ℝ} (hp : p ∈ harmonicSubmodule (Fin n) ℝ d)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    LinearMap.mixedDiscriminant
        (fun j : Fin (Module.finrank ℝ (ℝ ∙ (u : EuclideanSpace ℝ (Fin n)))ᗮ) ↦
          if j.val = 0 then
            ConvexBody.tangentialHessian (homogPolyExt d p) (u : EuclideanSpace ℝ (Fin n))
          else LinearMap.id) =
      (1 - (d : ℝ) * ((d : ℝ) + (n : ℝ) - 2) / ((n : ℝ) - 1)) * sphereEval p u := by
  have hu_ne : (u : EuclideanSpace ℝ (Fin n)) ≠ 0 := fun h0 ↦ by
    have := norm_eq_of_mem_sphere u; rw [h0, norm_zero] at this; norm_num at this
  have hfin : Module.finrank ℝ (ℝ ∙ (u : EuclideanSpace ℝ (Fin n)))ᗮ = n - 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (u : EuclideanSpace ℝ (Fin n)))
    rw [finrank_span_singleton hu_ne, finrank_euclideanSpace_fin] at hsum
    omega
  have hm : 1 ≤ Module.finrank ℝ (ℝ ∙ (u : EuclideanSpace ℝ (Fin n)))ᗮ := by omega
  have hcast : (Module.finrank ℝ (ℝ ∙ (u : EuclideanSpace ℝ (Fin n)))ᗮ : ℝ) = (n : ℝ) - 1 := by
    rw [hfin, Nat.cast_sub (by omega), Nat.cast_one]
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := mod_cast hn
    linarith
  rw [LinearMap.mixedDiscriminant_if_zero_id hm, trace_tangentialHessian_homogPolyExt hp u, hcast]
  field_simp [hn1_ne]

end HomogPolyExt

/-! ### Section 4: `L²(S^{n-1})` linear-form criterion and concrete `Fin 2` witness -/

section LinearFormCriterion

/-- **`L²(S^{n-1})` degree-`1` harmonic criterion**: for `1 ≤ n` and a continuous function
`g : C(S^{n-1}, ℝ)`, if `∫ u, g u * Y u ∂volume.toSphere = 0` for every degree `d ≠ 1` and every
`Y ∈ sphericalHarmonicSubmodule (Fin n) d`, then `g ∈ sphericalHarmonicSubmodule (Fin n) 1`. -/
theorem mem_sphericalHarmonicSubmodule_one_of_integral_mul_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {g : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)}
    (horth : ∀ d : ℕ, d ≠ 1 → ∀ Y ∈ sphericalHarmonicSubmodule (Fin n) d,
      ∫ u, g u * Y u ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere = 0) :
    g ∈ sphericalHarmonicSubmodule (Fin n) 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  let gLp : Lp ℝ 2 μ := ContinuousMap.toLp 2 μ ℝ g
  let V := sphericalHarmonicToSphereLpSubmodule (Fin n)
  let h₁ : Lp ℝ 2 μ := (V 1).starProjection gLp
  have hh₁_mem : h₁ ∈ V 1 := (V 1).starProjection_apply_mem gLp
  have hr_orth1 : gLp - h₁ ∈ (V 1)ᗮ := Submodule.sub_starProjection_mem_orthogonal gLp
  have hr_all : gLp - h₁ ∈ (⨆ d : ℕ, V d)ᗮ := by
    rw [Submodule.mem_orthogonal]
    refine fun w hw ↦ ?_
    refine Submodule.iSup_induction V (motive := fun w ↦ ⟪w, gLp - h₁⟫ = 0) hw
      (fun d f hf ↦ ?_) (by simp) (fun x y hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
    by_cases hd : d = 1
    · subst hd
      exact (Submodule.mem_orthogonal (V 1) (gLp - h₁)).mp hr_orth1 f hf
    · rw [inner_sub_right]
      obtain ⟨Y, hY, rfl⟩ := mem_sphericalHarmonicToSphereLpSubmodule_iff.mp hf
      have hgY : ⟪ContinuousMap.toLp 2 μ ℝ Y, gLp⟫ = 0 := by
        change ⟪ContinuousMap.toLp 2 μ ℝ Y, ContinuousMap.toLp 2 μ ℝ g⟫ = 0
        rw [L2.inner_def]
        refine (integral_congr_ae ?_).trans (horth d hd Y hY)
        filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ Y,
          ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ g] with u hYu hgu
        rw [RCLike.inner_apply, conj_trivial, hYu, hgu]
      let uY : V d :=
        ⟨ContinuousMap.toLp 2 μ ℝ Y, mem_sphericalHarmonicToSphereLpSubmodule_iff.mpr ⟨Y, hY, rfl⟩⟩
      have hh₁Y : ⟪ContinuousMap.toLp 2 μ ℝ Y, h₁⟫ = 0 :=
        orthogonalFamily_sphericalHarmonicToSphereLpSubmodule hd uY ⟨h₁, hh₁_mem⟩
      rw [hgY, hh₁Y, sub_self]
  rw [orthogonal_iSup_sphericalHarmonicToSphereLpSubmodule_eq_bot, Submodule.mem_bot] at hr_all
  have hgLp_eq : gLp = h₁ := sub_eq_zero.mp hr_all
  obtain ⟨Y₁, hY₁, hY₁_eq⟩ := mem_sphericalHarmonicToSphereLpSubmodule_iff.mp (hgLp_eq ▸ hh₁_mem)
  have hEq : Y₁ = g := ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) μ hY₁_eq
  exact hEq ▸ hY₁

/-- **`L²(S^{n-1})` linear-form characterization**: for `1 ≤ n` and `g : C(S^{n-1}, ℝ)`, if `g` is
orthogonal in `L²(volume.toSphere)` to `sphericalHarmonicSubmodule (Fin n) d` for all `d ≠ 1`, then
there exists `x : EuclideanSpace ℝ (Fin n)` such that `g u = ⟪x, u⟫` for every `u ∈ S^{n-1}`. -/
theorem exists_inner_eq_of_integral_mul_sphericalHarmonic_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {g : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)}
    (horth : ∀ d : ℕ, d ≠ 1 → ∀ Y ∈ sphericalHarmonicSubmodule (Fin n) d,
      ∫ u, g u * Y u ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere = 0) :
    ∃ x : EuclideanSpace ℝ (Fin n),
      ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        g u = ⟪x, (u : EuclideanSpace ℝ (Fin n))⟫ := by
  have hg1 := mem_sphericalHarmonicSubmodule_one_of_integral_mul_eq_zero hn horth
  obtain ⟨p, hp, rfl⟩ := mem_sphericalHarmonicSubmodule_iff.mp hg1
  have hp1 : p = ∑ i : Fin n, p.coeff (Finsupp.single i 1) • X i := by
    rw [← homogeneousComponent_one_eq_sum p,
      homogeneousComponent_eq_self (mem_harmonicSubmodule_iff.mp hp).1]
  refine ⟨(EuclideanSpace.equiv (Fin n) ℝ).symm fun i ↦ p.coeff (Finsupp.single i 1), fun u ↦ ?_⟩
  rw [sphereEval_apply, hp1]
  simp [PiLp.inner_apply, mul_comm]

/-- Concrete `[Nontrivial]` witness on `EuclideanSpace ℝ (Fin 2)`: for the degree-`2` harmonic
polynomial `p = X 0 ^ 2 - X 1 ^ 2`, the trace of `tangentialHessian (homogPolyExt 2 p) u` at every
`u ∈ S¹` equals `-3 * sphereEval p u` (non-identically-zero on `S¹`). -/
theorem trace_tangentialHessian_homogPolyExt_sub_sq_fin_two :
    let p : MvPolynomial (Fin 2) ℝ := X 0 ^ 2 - X 1 ^ 2
    p ∈ harmonicSubmodule (Fin 2) ℝ 2 ∧ sphereEval p ≠ 0 ∧
      ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        LinearMap.trace ℝ (ℝ ∙ (u : EuclideanSpace ℝ (Fin 2)))ᗮ
            (ConvexBody.tangentialHessian (homogPolyExt 2 p) (u : EuclideanSpace ℝ (Fin 2))) =
          -3 * sphereEval p u := by
  refine ⟨sub_sq_mem_harmonicSubmodule_fin_two,
    sphereEval_sub_sq_mem_sphericalHarmonicSubmodule_fin_two.2, fun u ↦ ?_⟩
  rw [trace_tangentialHessian_homogPolyExt sub_sq_mem_harmonicSubmodule_fin_two u]
  norm_num

end LinearFormCriterion

end MvPolynomial
