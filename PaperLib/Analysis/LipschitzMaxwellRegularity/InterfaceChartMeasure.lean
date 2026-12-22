module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.InterfaceGeometry

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Boundary Graph Chart Flattening and Local Divergence Formula

This module provides the geometric and measure-theoretic chart infrastructure on three-dimensional
$C^{1,1}$ and $C^{2,0}$ boundary graph charts `BoundaryGraphChart 3`:

* **Volume-preserving chart flattening**: `chartUnflatten` and `chartFlatten` map the flat
  cylinder `flatCylinder r₀` diffeomorphically onto a neighborhood of a boundary point, carrying
  `{y₂ > 0}` to $\Omega$, `{y₂ = 0}` to $\partial\Omega$, and `{y₂ < 0}` to
  $(\overline{\Omega})^{\mathrm{c}}$, with unit Jacobian determinant $|\det D\Phi| = 1$
  everywhere and explicit derivative and Lipschitz bounds.
* **Local graph divergence theorem**: on every $C^2$ chart cylinder, the divergence of a
  compactly supported $C^1$ vector field integrates over $\Omega$ to the graph integral of
  $\langle F(G_C(y')), \nu_C(y') \rangle \sqrt{1 + \|\nabla\psi(y')\|^2}\,dy'$.
-/

@[expose] public section

namespace MeasureTheory

open Filter Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

/-- Two-dimensional real Euclidean space $\mathbb{R}^2$ used for tangential boundary coordinates. -/
abbrev NsEuc2 : Type := EuclideanSpace ℝ (Fin 2)

section ChartFlattening

/-- The third standard basis vector $e_2 = (0, 0, 1) \in \mathbb{R}^3$. -/
noncomputable def e2V : Euclid3 := EuclideanSpace.single 2 1

/-- Unfolding of `e2V`. -/
theorem e2Vec_def : e2V = EuclideanSpace.single 2 1 := rfl

@[simp] theorem e2Vec_apply (i : Fin 3) : e2V i = if i = 2 then 1 else 0 := by
  fin_cases i <;> simp [e2V]

@[simp] theorem norm_e2V : ‖e2V‖ = 1 := by
  simp [e2V, PiLp.norm_single]

/-- Continuous linear map projecting $\mathbb{R}^3$ onto its first two tangential coordinates. -/
noncomputable def tangentialCoordL : Euclid3 →L[ℝ] NsEuc2 :=
  LinearMap.toContinuousLinearMap
    { toFun := tangentialCoord
      map_add' := tangentialCoord_add
      map_smul' := fun c x ↦ by ext i; simp }

@[simp] theorem tangentialCoordL_apply (x : Euclid3) :
    tangentialCoordL x = tangentialCoord x := rfl

theorem opNorm_tangentialCoordL_le_one : ‖tangentialCoordL‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa only [one_mul, tangentialCoordL_apply] using norm_tangentialCoord_le x

@[simp] theorem tangCoord_e2V : tangentialCoord e2V = 0 := by
  ext i; fin_cases i <;> simp [e2V]

@[simp] theorem tangCoord_smul_ns (c : ℝ) (x : Euclid3) :
    tangentialCoord (c • x) = c • tangentialCoord x := by
  ext i; simp

@[simp] theorem tangCoord_sub_ns (x y : Euclid3) :
    tangentialCoord (x - y) = tangentialCoord x - tangentialCoord y := by
  ext i; simp

/-- Orthogonal linear isometry $\mathbb{R}^3 \simeq \mathbb{R} \times \mathbb{R}^2$ placing the
vertical coordinate $x_2$ first so `TauCeti.W1p.hyperplaneTrace` applies directly. -/
noncomputable def nsSplit3Equiv : Euclid3 ≃ₗᵢ[ℝ] WithLp 2 (ℝ × NsEuc2) :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun x ↦ WithLp.toLp 2 (x 2, tangentialCoord x)
      invFun := fun p ↦ @euclideanSplitJoin 3 (WithLp.ofLp p).2 (WithLp.ofLp p).1
      left_inv := fun x ↦ by
        simpa [verticalCoord_apply_of_pos (by omega : 0 < 3)] using
          euclideanSplitJoin_tangentialCoord_verticalCoord x
      right_inv := fun p ↦ by
        apply WithLp.ofLp_injective
        ext
        · simp
        · simp
      map_add' := fun x y ↦ by
        apply WithLp.ofLp_injective
        ext
        · simp
        · simp
      map_smul' := fun c x ↦ by
        apply WithLp.ofLp_injective
        ext
        · simp
        · simp }
    (fun x ↦ by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
      have hsq := norm_sq_euclideanSplitJoin (by omega : 0 < 3) (tangentialCoord x) (x 2)
      have heq : @euclideanSplitJoin 3 (tangentialCoord x) (x 2) = x := by
        simpa [verticalCoord_apply_of_pos (by omega : 0 < 3)] using
          euclideanSplitJoin_tangentialCoord_verticalCoord x
      rw [heq] at hsq
      change ‖WithLp.toLp 2 (x 2, tangentialCoord x)‖ ^ 2 ≤ ‖x‖ ^ 2
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs]
      linarith)
    (fun p ↦ by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
      change ‖@euclideanSplitJoin 3 (WithLp.ofLp p).2 (WithLp.ofLp p).1‖ ^ 2 ≤ _
      have hsq :=
        norm_sq_euclideanSplitJoin (by omega : 0 < 3) (WithLp.ofLp p).2 (WithLp.ofLp p).1
      change ‖@euclideanSplitJoin 3 (WithLp.ofLp p).2 (WithLp.ofLp p).1‖ ^ 2 ≤
        ‖(WithLp.ofLp p).1‖ ^ 2 + ‖(WithLp.ofLp p).2‖ ^ 2
      simp only [Real.norm_eq_abs, sq_abs]
      linarith)

@[simp] theorem euclid3SplitEquiv_apply (x : Euclid3) :
    nsSplit3Equiv x = WithLp.toLp 2 (x 2, tangentialCoord x) := rfl

@[simp] theorem euclid3SplitEquiv_symm_apply (p : WithLp 2 (ℝ × NsEuc2)) :
    nsSplit3Equiv.symm p = @euclideanSplitJoin 3 (WithLp.ofLp p).2 (WithLp.ofLp p).1 := rfl

/-- Open flat cylinder $\{y \in \mathbb{R}^3 : \|y'\| < r_0,\; |y_2| < r_0\}$. -/
def flatCylinder (r₀ : ℝ) : Set Euclid3 :=
  {y | ‖tangentialCoord y‖ < r₀ ∧ |y 2| < r₀}

theorem flatCylinder_def (r₀ : ℝ) :
    flatCylinder r₀ = {y | ‖tangentialCoord y‖ < r₀ ∧ |y 2| < r₀} := rfl

@[simp] theorem mem_flatCylinder {r₀ : ℝ} {y : Euclid3} :
    y ∈ flatCylinder r₀ ↔ ‖tangentialCoord y‖ < r₀ ∧ |y 2| < r₀ := Iff.rfl

theorem isOpen_flatCylinder (r₀ : ℝ) : IsOpen (flatCylinder r₀) :=
  (isOpen_lt tangentialCoordL.continuous.norm continuous_const).inter
    (isOpen_lt (EuclideanSpace.proj (2 : Fin 3)).continuous.abs continuous_const)

/-- Unflattening diffeomorphism $\Phi_C(y', t) = C.\mathrm{fromCoord}(y', t + \psi(y'))$ sending
the flat hyperplane $\{y_2 = 0\}$ to the boundary graph $\{y_2 = \psi(y')\}$. -/
noncomputable def chartUnflatten (C : BoundaryGraphChart 3) (y : Euclid3) : Euclid3 :=
  C.fromCoord (y + C.profile (tangentialCoord y) • e2V)

theorem chartUnflatten_def (C : BoundaryGraphChart 3) :
    chartUnflatten C = fun y ↦ C.fromCoord (y + C.profile (tangentialCoord y) • e2V) := rfl

theorem chartUnflatten_apply (C : BoundaryGraphChart 3) (y : Euclid3) :
    chartUnflatten C y = C.fromCoord (y + C.profile (tangentialCoord y) • e2V) := rfl

/-- Flattening diffeomorphism $\Psi_C(x) = C.\mathrm{toCoord}(x) - \psi((C.\mathrm{toCoord}\,x)')
\,e_2$, inverse to `chartUnflatten C`. -/
noncomputable def chartFlatten (C : BoundaryGraphChart 3) (x : Euclid3) : Euclid3 :=
  C.toCoord x - C.profile (tangentialCoord (C.toCoord x)) • e2V

theorem chartFlatten_def (C : BoundaryGraphChart 3) :
    chartFlatten C =
      fun x ↦ C.toCoord x - C.profile (tangentialCoord (C.toCoord x)) • e2V := rfl

theorem chartFlatten_apply (C : BoundaryGraphChart 3) (x : Euclid3) :
    chartFlatten C x = C.toCoord x - C.profile (tangentialCoord (C.toCoord x)) • e2V := rfl

/-- Boundary graph parametrization $G_C(y') = C.\mathrm{fromCoord}(y', \psi(y'))$. -/
noncomputable def chartGraphMap (C : BoundaryGraphChart 3) (y' : NsEuc2) : Euclid3 :=
  C.fromCoord (@euclideanSplitJoin 3 y' (C.profile y'))

theorem chartGraphMap_def (C : BoundaryGraphChart 3) :
    chartGraphMap C = fun y' ↦ C.fromCoord (@euclideanSplitJoin 3 y' (C.profile y')) := rfl

theorem chartGraphMap_apply (C : BoundaryGraphChart 3) (y' : NsEuc2) :
    chartGraphMap C y' = C.fromCoord (@euclideanSplitJoin 3 y' (C.profile y')) := rfl

@[simp] theorem chartFlatten_chartUnflatten (C : BoundaryGraphChart 3) (y : Euclid3) :
    chartFlatten C (chartUnflatten C y) = y := by
  simp [chartFlatten_apply, chartUnflatten_apply]

@[simp] theorem chartUnflatten_chartFlatten (C : BoundaryGraphChart 3) (x : Euclid3) :
    chartUnflatten C (chartFlatten C x) = x := by
  simp [chartFlatten_apply, chartUnflatten_apply]

theorem chartUnflatten_injective (C : BoundaryGraphChart 3) :
    Function.Injective (chartUnflatten C) :=
  Function.LeftInverse.injective (chartFlatten_chartUnflatten C)

theorem chartFlatten_injective (C : BoundaryGraphChart 3) :
    Function.Injective (chartFlatten C) :=
  Function.LeftInverse.injective (chartUnflatten_chartFlatten C)

theorem chartUnflatten_splitJoin_zero (C : BoundaryGraphChart 3) (y' : NsEuc2) :
    chartUnflatten C (@euclideanSplitJoin 3 y' 0) = chartGraphMap C y' := by
  rw [chartUnflatten_apply, chartGraphMap_apply]
  congr 1
  ext i
  fin_cases i <;> simp

theorem tangentialCoord_toCoord_chartUnflatten (C : BoundaryGraphChart 3) (y : Euclid3) :
    tangentialCoord (C.toCoord (chartUnflatten C y)) = tangentialCoord y := by
  simp [chartUnflatten_apply]

theorem verticalCoord_toCoord_chartUnflatten (C : BoundaryGraphChart 3) (y : Euclid3) :
    verticalCoord (C.toCoord (chartUnflatten C y)) = y 2 + C.profile (tangentialCoord y) := by
  simp [chartUnflatten_apply]

/-- If `C.profile 0 = 0` and `C.profile` is `M`-Lipschitz, then `chartUnflatten C` maps
`flatCylinder r₀` into the cylinder `C.fromCoord '' boundaryCylinder 3 r₀ M`. -/
theorem toCoord_chartUnflatten_mem_boundaryCylinder (C : BoundaryGraphChart 3)
    {r₀ M : ℝ} (hM : 0 ≤ M) (h0 : C.profile 0 = 0)
    (hlip : ∀ a b : NsEuc2, |C.profile a - C.profile b| ≤ M * ‖a - b‖)
    {y : Euclid3} (hy : y ∈ flatCylinder r₀) :
    C.toCoord (chartUnflatten C y) ∈ boundaryCylinder 3 r₀ M := by
  rcases mem_flatCylinder.mp hy with ⟨hy', hy2⟩
  rw [mem_boundaryCylinder, tangentialCoord_toCoord_chartUnflatten,
    verticalCoord_toCoord_chartUnflatten]
  refine ⟨hy', ?_⟩
  have hprof : |C.profile (tangentialCoord y)| ≤ M * ‖tangentialCoord y‖ := by
    simpa [h0] using hlip (tangentialCoord y) 0
  have hMr : M * ‖tangentialCoord y‖ ≤ M * r₀ := mul_le_mul_of_nonneg_left hy'.le hM
  have hr₀ : 0 < r₀ := (norm_nonneg _).trans_lt hy'
  calc |y 2 + C.profile (tangentialCoord y)|
    _ ≤ |y 2| + |C.profile (tangentialCoord y)| := abs_add_le _ _
    _ < r₀ + M * r₀ := by linarith
    _ < (2 * M + 2) * r₀ := by nlinarith

theorem chartUnflatten_mem_iff_of_matchesCylinder (C : BoundaryGraphChart 3)
    {r₀ M : ℝ} {Ω : Set Euclid3} (hM : 0 ≤ M) (h0 : C.profile 0 = 0)
    (hlip : ∀ a b : NsEuc2, |C.profile a - C.profile b| ≤ M * ‖a - b‖)
    (hmatch : C.MatchesCylinder r₀ M Ω) {y : Euclid3} (hy : y ∈ flatCylinder r₀) :
    (chartUnflatten C y ∈ Ω ↔ 0 < y 2) ∧
    (chartUnflatten C y ∈ frontier Ω ↔ y 2 = 0) := by
  have hcyl := toCoord_chartUnflatten_mem_boundaryCylinder C hM h0 hlip hy
  have ⟨h1m, h2m⟩ := BoundaryGraphChart.matchesCylinder_iff.mp hmatch
  have h1 : chartUnflatten C y ∈ Ω ↔
      C.toCoord (chartUnflatten C y) ∈ C.toCoord '' Ω ∩ boundaryCylinder 3 r₀ M := by
    simp [C.mem_image_toCoord, hcyl]
  have h2 : chartUnflatten C y ∈ frontier Ω ↔
      C.toCoord (chartUnflatten C y) ∈
        C.toCoord '' frontier Ω ∩ boundaryCylinder 3 r₀ M := by
    simp [C.mem_image_toCoord, hcyl]
  rw [h1, h2, h1m, h2m]
  simp only [mem_ofPred_eq, hcyl, true_and, tangentialCoord_toCoord_chartUnflatten,
    verticalCoord_toCoord_chartUnflatten]
  constructor
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith

theorem chartUnflatten_notMem_closure_iff (C : BoundaryGraphChart 3)
    {r₀ M : ℝ} {Ω : Set Euclid3} (hΩ : IsOpen Ω) (hM : 0 ≤ M) (h0 : C.profile 0 = 0)
    (hlip : ∀ a b : NsEuc2, |C.profile a - C.profile b| ≤ M * ‖a - b‖)
    (hmatch : C.MatchesCylinder r₀ M Ω) {y : Euclid3} (hy : y ∈ flatCylinder r₀) :
    chartUnflatten C y ∉ closure Ω ↔ y 2 < 0 := by
  have hiff := chartUnflatten_mem_iff_of_matchesCylinder C hM h0 hlip hmatch hy
  have hcl : closure Ω = Ω ∪ frontier Ω := by
    rw [hΩ.frontier_eq]; exact (union_sdiff_cancel subset_closure).symm
  rw [hcl, mem_union, not_or, hiff.1, hiff.2]
  constructor
  · rintro ⟨h1, h2⟩; exact lt_of_le_of_ne (not_lt.mp h1) h2
  · intro h; exact ⟨not_lt.mpr h.le, h.ne⟩

theorem chartFlatten_mapsTo_flatCylinder_of_ball (C : BoundaryGraphChart 3)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 ≤ M) (h0 : C.profile 0 = 0)
    (hlip : ∀ a b : NsEuc2, |C.profile a - C.profile b| ≤ M * ‖a - b‖) :
    MapsTo (chartFlatten C) (ball C.center (r₀ / (M + 2))) (flatCylinder r₀) := by
  intro x hx
  rw [mem_ball, dist_eq_norm] at hx
  have hnorm : ‖C.toCoord x‖ < r₀ / (M + 2) := by
    rwa [BoundaryGraphChart.toCoord_apply, C.rotation.norm_map]
  have hM2 : (0 : ℝ) < M + 2 := by linarith
  have hr_lt : r₀ / (M + 2) < r₀ := (div_lt_iff₀ hM2).mpr (by nlinarith)
  rw [mem_flatCylinder, chartFlatten_apply]
  have ht : tangentialCoord (C.toCoord x - C.profile (tangentialCoord (C.toCoord x)) • e2V) =
      tangentialCoord (C.toCoord x) := by
    simp
  rw [ht]
  have ht_lt : ‖tangentialCoord (C.toCoord x)‖ < r₀ / (M + 2) :=
    (norm_tangentialCoord_le _).trans_lt hnorm
  refine ⟨ht_lt.trans hr_lt, ?_⟩
  have hv_le : |C.toCoord x 2| ≤ ‖C.toCoord x‖ := PiLp.norm_apply_le (C.toCoord x) 2
  have hp_le : |C.profile (tangentialCoord (C.toCoord x))| ≤
      M * ‖tangentialCoord (C.toCoord x)‖ := by
    simpa [h0] using hlip (tangentialCoord (C.toCoord x)) 0
  have hcoord : (C.toCoord x - C.profile (tangentialCoord (C.toCoord x)) • e2V) 2 =
      C.toCoord x 2 - C.profile (tangentialCoord (C.toCoord x)) := by simp
  rw [hcoord]
  have hsum : (1 + M) * (r₀ / (M + 2)) < r₀ := by
    rw [mul_div_assoc', div_lt_iff₀ hM2]; nlinarith
  calc |C.toCoord x 2 - C.profile (tangentialCoord (C.toCoord x))|
    _ ≤ |C.toCoord x 2| + |C.profile (tangentialCoord (C.toCoord x))| := abs_sub _ _
    _ ≤ ‖C.toCoord x‖ + M * ‖tangentialCoord (C.toCoord x)‖ := add_le_add hv_le hp_le
    _ < r₀ / (M + 2) + M * (r₀ / (M + 2)) := by nlinarith
    _ = (1 + M) * (r₀ / (M + 2)) := by ring
    _ < r₀ := hsum

/-- Smoothness of `chartUnflatten C` when `C.profile` is `C^k`. -/
theorem contDiff_chartUnflatten {k : WithTop ℕ∞} (C : BoundaryGraphChart 3)
    (hψ : ContDiff ℝ k C.profile) : ContDiff ℝ k (chartUnflatten C) := by
  have h1 : ContDiff ℝ k (fun y : Euclid3 ↦ y + C.profile (tangentialCoord y) • e2V) :=
    contDiff_id.add ((hψ.comp tangentialCoordL.contDiff).smul contDiff_const)
  rw [chartUnflatten_def]
  simp_rw [BoundaryGraphChart.fromCoord_apply]
  exact contDiff_const.add (C.rotation.symm.contDiff.comp h1)

/-- Smoothness of `chartFlatten C` when `C.profile` is `C^k`. -/
theorem contDiff_chartFlatten {k : WithTop ℕ∞} (C : BoundaryGraphChart 3)
    (hψ : ContDiff ℝ k C.profile) : ContDiff ℝ k (chartFlatten C) := by
  have hto : ContDiff ℝ k C.toCoord := by
    rw [BoundaryGraphChart.toCoord_def]
    exact C.rotation.contDiff.comp (contDiff_id.sub contDiff_const)
  exact hto.sub ((hψ.comp (tangentialCoordL.contDiff.comp hto)).smul contDiff_const)

/-- Explicit Fréchet derivative of `chartUnflatten C`. -/
theorem hasFDerivAt_chartUnflatten (C : BoundaryGraphChart 3)
    (hψ : Differentiable ℝ C.profile) (y : Euclid3) :
    HasFDerivAt (chartUnflatten C)
      (C.rotation.symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.id ℝ Euclid3 +
          ((fderiv ℝ C.profile (tangentialCoord y)).comp tangentialCoordL).smulRight e2V))
      y := by
  have h1 : HasFDerivAt (fun z : Euclid3 ↦ C.profile (tangentialCoord z))
      ((fderiv ℝ C.profile (tangentialCoord y)).comp tangentialCoordL) y :=
    (hψ (tangentialCoord y)).hasFDerivAt.comp y tangentialCoordL.hasFDerivAt
  have h2 : HasFDerivAt (fun z : Euclid3 ↦ z + C.profile (tangentialCoord z) • e2V)
      (ContinuousLinearMap.id ℝ Euclid3 +
        ((fderiv ℝ C.profile (tangentialCoord y)).comp tangentialCoordL).smulRight e2V) y :=
    (hasFDerivAt_id y).add (h1.smul_const e2V)
  have h3 := C.rotation.symm.toContinuousLinearMap.hasFDerivAt.comp y h2
  have h4 := h3.const_add C.center
  rw [chartUnflatten_def]
  simpa [BoundaryGraphChart.fromCoord_apply] using h4

theorem fderiv_chartUnflatten (C : BoundaryGraphChart 3)
    (hψ : Differentiable ℝ C.profile) (y : Euclid3) :
    fderiv ℝ (chartUnflatten C) y =
      C.rotation.symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.id ℝ Euclid3 +
          ((fderiv ℝ C.profile (tangentialCoord y)).comp tangentialCoordL).smulRight e2V) :=
  (hasFDerivAt_chartUnflatten C hψ y).fderiv

/-- Explicit Fréchet derivative of `chartFlatten C`. -/
theorem hasFDerivAt_chartFlatten (C : BoundaryGraphChart 3)
    (hψ : Differentiable ℝ C.profile) (x : Euclid3) :
    HasFDerivAt (chartFlatten C)
      ((ContinuousLinearMap.id ℝ Euclid3 -
        ((fderiv ℝ C.profile (tangentialCoord (C.toCoord x))).comp tangentialCoordL).smulRight
          e2V).comp C.rotation.toContinuousLinearMap) x := by
  have hto : HasFDerivAt C.toCoord C.rotation.toContinuousLinearMap x := by
    have hsub : HasFDerivAt (fun z : Euclid3 ↦ z - C.center)
        (ContinuousLinearMap.id ℝ Euclid3) x := (hasFDerivAt_id x).sub_const C.center
    have hcomp : HasFDerivAt (fun z : Euclid3 ↦ C.rotation (z - C.center))
        (C.rotation.toContinuousLinearMap.comp (ContinuousLinearMap.id ℝ Euclid3)) x :=
      C.rotation.toContinuousLinearMap.hasFDerivAt.comp x hsub
    rw [BoundaryGraphChart.toCoord_def,
      ← ContinuousLinearMap.comp_id C.rotation.toContinuousLinearMap]
    exact hcomp
  have h1 : HasFDerivAt (fun z : Euclid3 ↦ C.profile (tangentialCoord (C.toCoord z)))
      (((fderiv ℝ C.profile (tangentialCoord (C.toCoord x))).comp tangentialCoordL).comp
        C.rotation.toContinuousLinearMap) x :=
    (hψ (tangentialCoord (C.toCoord x))).hasFDerivAt.comp x
      (tangentialCoordL.hasFDerivAt.comp x hto)
  have h2 := hto.sub (h1.smul_const e2V)
  refine h2.congr_fderiv ?_
  ext v i; simp

theorem fderiv_chartFlatten (C : BoundaryGraphChart 3)
    (hψ : Differentiable ℝ C.profile) (x : Euclid3) :
    fderiv ℝ (chartFlatten C) x =
      (ContinuousLinearMap.id ℝ Euclid3 -
        ((fderiv ℝ C.profile (tangentialCoord (C.toCoord x))).comp tangentialCoordL).smulRight
          e2V).comp C.rotation.toContinuousLinearMap :=
  (hasFDerivAt_chartFlatten C hψ x).fderiv

/-- Determinant of a vertical shear `id + (L ∘ tangentialCoordL).smulRight e2V` equals `1`. -/
private lemma det_id_add_sh_ns (L : NsEuc2 →L[ℝ] ℝ) :
    (ContinuousLinearMap.id ℝ Euclid3 + (L.comp tangentialCoordL).smulRight e2V).det = 1 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let T : Euclid3 →L[ℝ] Euclid3 :=
    ContinuousLinearMap.id ℝ Euclid3 + (L.comp tangentialCoordL).smulRight e2V
  change T.toLinearMap.det = 1
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three]
  have hentry : ∀ i j : Fin 3,
      LinearMap.toMatrix b b T.toLinearMap i j = (T (EuclideanSpace.single j 1)) i := by
    intro i j
    rw [LinearMap.toMatrix_apply]
    simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
  have h2 : tangentialCoord (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 0 :=
    tangCoord_e2V
  simp only [hentry, T, FunLike.coe_add, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, tangentialCoordL_apply,
    Pi.add_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e2Vec_apply, PiLp.single_apply,
    h2, map_zero]
  norm_num

private lemma abs_det_lie_ns (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3) :
    |(Q.toContinuousLinearMap : Euclid3 →L[ℝ] Euclid3).det| = 1 := by
  let eb := EuclideanSpace.basisFun (Fin 3) ℝ
  let b := eb.toBasis
  have hQ : (Q.toContinuousLinearMap : Euclid3 →L[ℝ] Euclid3).det *
      (Q.symm.toContinuousLinearMap : Euclid3 →L[ℝ] Euclid3).det = 1 := by
    have hc : Q.toContinuousLinearMap.toLinearMap.comp Q.symm.toContinuousLinearMap.toLinearMap =
        LinearMap.id := by ext x; simp
    have hd := congrArg LinearMap.det hc
    rw [LinearMap.det_comp, LinearMap.det_id] at hd
    exact hd
  have hM : LinearMap.toMatrix b b Q.symm.toContinuousLinearMap.toLinearMap =
      Matrix.transpose (LinearMap.toMatrix b b Q.toContinuousLinearMap.toLinearMap) := by
    ext i j
    rw [Matrix.transpose_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    have hrepr : ∀ (x : Euclid3) (k : Fin 3), b.repr x k = ⟪eb k, x⟫_ℝ := fun x k ↦ by
      simpa [b] using eb.repr_apply_apply x k
    rw [hrepr, hrepr]
    have hflip := Q.inner_map_eq_flip (eb i) (eb j)
    simpa [b, real_inner_comm] using hflip.symm
  have hdet_eq : (Q.symm.toContinuousLinearMap : Euclid3 →L[ℝ] Euclid3).det =
      (Q.toContinuousLinearMap : Euclid3 →L[ℝ] Euclid3).det := by
    change Q.symm.toContinuousLinearMap.toLinearMap.det = Q.toContinuousLinearMap.toLinearMap.det
    rw [← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix b, hM, Matrix.det_transpose]
  rw [hdet_eq, ← sq] at hQ
  have hsq : |(Q.toContinuousLinearMap : Euclid3 →L[ℝ] Euclid3).det| ^ 2 = 1 := by
    rw [sq_abs]; exact hQ
  nlinarith [abs_nonneg (Q.toContinuousLinearMap : Euclid3 →L[ℝ] Euclid3).det]

/-- Unit Jacobian determinant $|\det D(\mathrm{chartUnflatten}\,C)(y)| = 1$ everywhere. -/
theorem abs_det_fderiv_chartUnflatten (C : BoundaryGraphChart 3)
    (hψ : Differentiable ℝ C.profile) (y : Euclid3) :
    |(fderiv ℝ (chartUnflatten C) y).det| = 1 := by
  rw [fderiv_chartUnflatten C hψ y]
  change |(C.rotation.symm.toContinuousLinearMap.toLinearMap.comp
    (ContinuousLinearMap.id ℝ Euclid3 +
      ((fderiv ℝ C.profile (tangentialCoord y)).comp tangentialCoordL).smulRight
        e2V).toLinearMap).det| = 1
  rw [LinearMap.det_comp, abs_mul]
  change |(C.rotation.symm.toContinuousLinearMap : Euclid3 →L[ℝ] Euclid3).det| *
    |(ContinuousLinearMap.id ℝ Euclid3 +
      ((fderiv ℝ C.profile (tangentialCoord y)).comp tangentialCoordL).smulRight e2V).det| = 1
  rw [abs_det_lie_ns C.rotation.symm, det_id_add_sh_ns, abs_one, mul_one]

/-- Unit Jacobian determinant $|\det D(\mathrm{chartFlatten}\,C)(x)| = 1$ everywhere. -/
theorem abs_det_fderiv_chartFlatten (C : BoundaryGraphChart 3)
    (hψ : Differentiable ℝ C.profile) (x : Euclid3) :
    |(fderiv ℝ (chartFlatten C) x).det| = 1 := by
  rw [fderiv_chartFlatten C hψ x]
  have hneg : ContinuousLinearMap.id ℝ Euclid3 -
      ((fderiv ℝ C.profile (tangentialCoord (C.toCoord x))).comp tangentialCoordL).smulRight
        e2V =
      ContinuousLinearMap.id ℝ Euclid3 +
      ((-(fderiv ℝ C.profile (tangentialCoord (C.toCoord x)))).comp tangentialCoordL).smulRight
        e2V := by ext v i; simp [sub_eq_add_neg]
  rw [hneg]
  change |((ContinuousLinearMap.id ℝ Euclid3 +
    ((-(fderiv ℝ C.profile (tangentialCoord (C.toCoord x)))).comp tangentialCoordL).smulRight
      e2V).toLinearMap.comp C.rotation.toContinuousLinearMap.toLinearMap).det| = 1
  rw [LinearMap.det_comp, abs_mul]
  change |(ContinuousLinearMap.id ℝ Euclid3 +
    ((-(fderiv ℝ C.profile (tangentialCoord (C.toCoord x)))).comp tangentialCoordL).smulRight
      e2V).det| *
    |(C.rotation.toContinuousLinearMap : Euclid3 →L[ℝ] Euclid3).det| = 1
  rw [det_id_add_sh_ns, abs_one, one_mul, abs_det_lie_ns C.rotation]

theorem norm_fderiv_chartUnflatten_le (C : BoundaryGraphChart 3)
    (hψ : Differentiable ℝ C.profile) {M : ℝ}
    (hM : ∀ y', ‖fderiv ℝ C.profile y'‖ ≤ M) (y : Euclid3) :
    ‖fderiv ℝ (chartUnflatten C) y‖ ≤ 1 + M := by
  rw [fderiv_chartUnflatten C hψ y]
  refine ContinuousLinearMap.opNorm_le_bound _
    (by linarith [norm_nonneg (fderiv ℝ C.profile 0), hM 0]) fun v ↦ ?_
  have hrot : ∀ u : Euclid3, C.rotation.symm.toContinuousLinearMap u = C.rotation.symm u :=
    fun _ ↦ rfl
  rw [ContinuousLinearMap.comp_apply, hrot, C.rotation.symm.norm_map, FunLike.coe_add,
    Pi.add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, tangentialCoordL_apply]
  have h1 : ‖fderiv ℝ C.profile (tangentialCoord y) (tangentialCoord v) • e2V‖ ≤
      M * ‖v‖ := by
    rw [norm_smul, norm_e2V, mul_one]
    calc ‖fderiv ℝ C.profile (tangentialCoord y) (tangentialCoord v)‖
      _ ≤ ‖fderiv ℝ C.profile (tangentialCoord y)‖ * ‖tangentialCoord v‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ M * ‖v‖ := mul_le_mul (hM _) (norm_tangentialCoord_le v) (norm_nonneg _)
          ((norm_nonneg _).trans (hM 0))
  calc ‖v + fderiv ℝ C.profile (tangentialCoord y) (tangentialCoord v) • e2V‖
    _ ≤ ‖v‖ + ‖fderiv ℝ C.profile (tangentialCoord y) (tangentialCoord v) • e2V‖ :=
        norm_add_le _ _
    _ ≤ ‖v‖ + M * ‖v‖ := add_le_add le_rfl h1
    _ = (1 + M) * ‖v‖ := by ring

theorem norm_fderiv_chartFlatten_le (C : BoundaryGraphChart 3)
    (hψ : Differentiable ℝ C.profile) {M : ℝ}
    (hM : ∀ y', ‖fderiv ℝ C.profile y'‖ ≤ M) (x : Euclid3) :
    ‖fderiv ℝ (chartFlatten C) x‖ ≤ 1 + M := by
  rw [fderiv_chartFlatten C hψ x]
  refine ContinuousLinearMap.opNorm_le_bound _
    (by linarith [norm_nonneg (fderiv ℝ C.profile 0), hM 0]) fun v ↦ ?_
  have hrot : ∀ u : Euclid3, C.rotation.toContinuousLinearMap u = C.rotation u := fun _ ↦ rfl
  rw [ContinuousLinearMap.comp_apply, FunLike.coe_sub, Pi.sub_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, tangentialCoordL_apply, hrot]
  set w := C.rotation v
  have hw : ‖w‖ = ‖v‖ := C.rotation.norm_map v
  have h1 :
      ‖fderiv ℝ C.profile (tangentialCoord (C.toCoord x)) (tangentialCoord w) • e2V‖ ≤
        M * ‖v‖ := by
    rw [norm_smul, norm_e2V, mul_one]
    calc ‖fderiv ℝ C.profile (tangentialCoord (C.toCoord x)) (tangentialCoord w)‖
      _ ≤ ‖fderiv ℝ C.profile (tangentialCoord (C.toCoord x))‖ * ‖tangentialCoord w‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ M * ‖v‖ := by
          rw [← hw]
          exact mul_le_mul (hM _) (norm_tangentialCoord_le w) (norm_nonneg _)
            ((norm_nonneg _).trans (hM 0))
  calc ‖w - fderiv ℝ C.profile (tangentialCoord (C.toCoord x)) (tangentialCoord w) • e2V‖
    _ ≤ ‖w‖ +
        ‖fderiv ℝ C.profile (tangentialCoord (C.toCoord x)) (tangentialCoord w) • e2V‖ :=
        norm_sub_le _ _
    _ ≤ ‖v‖ + M * ‖v‖ := by rw [hw]; exact add_le_add le_rfl h1
    _ = (1 + M) * ‖v‖ := by ring

theorem lipschitzWith_fderiv_chartUnflatten (C : BoundaryGraphChart 3)
    (hψ : Differentiable ℝ C.profile) {K : ℝ≥0}
    (hK : LipschitzWith K (fderiv ℝ C.profile)) :
    LipschitzWith K (fderiv ℝ (chartUnflatten C)) := by
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, fderiv_chartUnflatten C hψ y₁,
    fderiv_chartUnflatten C hψ y₂]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hrot : ∀ u : Euclid3, C.rotation.symm.toContinuousLinearMap u = C.rotation.symm u :=
    fun _ ↦ rfl
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, hrot]
  rw [← map_sub, C.rotation.symm.norm_map]
  change ‖v + fderiv ℝ C.profile (tangentialCoord y₁) (tangentialCoord v) • e2V -
      (v + fderiv ℝ C.profile (tangentialCoord y₂) (tangentialCoord v) • e2V)‖ ≤ _
  rw [show v + fderiv ℝ C.profile (tangentialCoord y₁) (tangentialCoord v) • e2V -
      (v + fderiv ℝ C.profile (tangentialCoord y₂) (tangentialCoord v) • e2V) =
      (fderiv ℝ C.profile (tangentialCoord y₁) - fderiv ℝ C.profile (tangentialCoord y₂))
        (tangentialCoord v) • e2V by
      simp [sub_smul],
    norm_smul, norm_e2V, mul_one]
  calc
    ‖(fderiv ℝ C.profile (tangentialCoord y₁) - fderiv ℝ C.profile (tangentialCoord y₂))
      (tangentialCoord v)‖
    _ ≤ ‖fderiv ℝ C.profile (tangentialCoord y₁) -
          fderiv ℝ C.profile (tangentialCoord y₂)‖ * ‖tangentialCoord v‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (K * ‖tangentialCoord y₁ - tangentialCoord y₂‖) * ‖v‖ := by
        have hdist := hK.dist_le_mul (tangentialCoord y₁) (tangentialCoord y₂)
        rw [dist_eq_norm, dist_eq_norm] at hdist
        exact mul_le_mul hdist (norm_tangentialCoord_le v) (norm_nonneg _) (by positivity)
    _ ≤ (K * ‖y₁ - y₂‖) * ‖v‖ := by
        gcongr; rw [← tangCoord_sub_ns]; exact norm_tangentialCoord_le _

theorem lipschitzWith_fderiv_chartFlatten (C : BoundaryGraphChart 3)
    (hψ : Differentiable ℝ C.profile) {K : ℝ≥0}
    (hK : LipschitzWith K (fderiv ℝ C.profile)) :
    LipschitzWith K (fderiv ℝ (chartFlatten C)) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, fderiv_chartFlatten C hψ x₁, fderiv_chartFlatten C hψ x₂]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hrot : ∀ u : Euclid3, C.rotation.toContinuousLinearMap u = C.rotation u := fun _ ↦ rfl
  simp only [sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, hrot]
  set w := C.rotation v
  have hw : ‖w‖ = ‖v‖ := C.rotation.norm_map v
  change ‖w - fderiv ℝ C.profile (tangentialCoord (C.toCoord x₁))
        (tangentialCoord w) • e2V -
      (w - fderiv ℝ C.profile (tangentialCoord (C.toCoord x₂))
        (tangentialCoord w) • e2V)‖ ≤ _
  rw [show w -
        fderiv ℝ C.profile (tangentialCoord (C.toCoord x₁)) (tangentialCoord w) • e2V -
      (w - fderiv ℝ C.profile (tangentialCoord (C.toCoord x₂)) (tangentialCoord w) • e2V) =
      -((fderiv ℝ C.profile (tangentialCoord (C.toCoord x₁)) -
        fderiv ℝ C.profile (tangentialCoord (C.toCoord x₂))) (tangentialCoord w) • e2V) by
      simp [sub_smul],
    norm_neg, norm_smul, norm_e2V, mul_one]
  have hrot_sub : C.toCoord x₁ - C.toCoord x₂ = C.rotation (x₁ - x₂) := by
    simp [BoundaryGraphChart.toCoord_apply, map_sub]
  calc ‖(fderiv ℝ C.profile (tangentialCoord (C.toCoord x₁)) -
        fderiv ℝ C.profile (tangentialCoord (C.toCoord x₂))) (tangentialCoord w)‖
    _ ≤ ‖fderiv ℝ C.profile (tangentialCoord (C.toCoord x₁)) -
          fderiv ℝ C.profile (tangentialCoord (C.toCoord x₂))‖ * ‖tangentialCoord w‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (K * ‖tangentialCoord (C.toCoord x₁) -
          tangentialCoord (C.toCoord x₂)‖) * ‖v‖ := by
        have hdist := hK.dist_le_mul (tangentialCoord (C.toCoord x₁))
          (tangentialCoord (C.toCoord x₂))
        rw [dist_eq_norm, dist_eq_norm] at hdist
        rw [← hw]
        exact mul_le_mul hdist (norm_tangentialCoord_le w) (norm_nonneg _) (by positivity)
    _ ≤ (K * ‖x₁ - x₂‖) * ‖v‖ := by
        gcongr
        rw [← tangCoord_sub_ns, hrot_sub]
        exact (norm_tangentialCoord_le _).trans_eq (C.rotation.norm_map _)

/-- From `HasCkHolderBoundary 1 1` or `2 0` bounds on `C.profile`, deduce `M`-Lipschitzness of
`fderiv ℝ C.profile` and uniform bound `‖fderiv ℝ C.profile y'‖ ≤ M`. -/
theorem ns_fderiv_bounds_c11 {ψ : NsEuc2 → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hcd : ContDiff ℝ 1 ψ)
    (hbd : ∀ m ≤ 1, ∀ x : NsEuc2, ‖iteratedFDeriv ℝ m ψ x‖ ≤ M)
    (hhold : ∀ a b : NsEuc2,
      ‖iteratedFDeriv ℝ 1 ψ a - iteratedFDeriv ℝ 1 ψ b‖ ≤ M * ‖a - b‖) :
    Differentiable ℝ ψ ∧ (∀ x, ‖fderiv ℝ ψ x‖ ≤ M) ∧
      LipschitzWith M.toNNReal (fderiv ℝ ψ) := by
  refine ⟨hcd.differentiable one_ne_zero, fun x ↦ ?_,
    LipschitzWith.of_dist_le_mul fun a b ↦ ?_⟩
  · simpa [norm_iteratedFDeriv_one] using hbd 1 le_rfl x
  · rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal M hM]
    have heq : ‖fderiv ℝ ψ a - fderiv ℝ ψ b‖ =
        ‖iteratedFDeriv ℝ 1 ψ a - iteratedFDeriv ℝ 1 ψ b‖ := by
      have h1 : ∀ c : NsEuc2,
          (continuousMultilinearCurryFin1 ℝ NsEuc2 ℝ) (iteratedFDeriv ℝ 1 ψ c) =
            fderiv ℝ ψ c :=
        fun c ↦ by ext v; simp [iteratedFDeriv_one_apply]
      rw [← h1 a, ← h1 b, ← map_sub]
      exact (continuousMultilinearCurryFin1 ℝ NsEuc2 ℝ).norm_map _
    rw [heq]
    exact hhold a b

theorem fderiv_bounds_of_c20 {ψ : NsEuc2 → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hcd : ContDiff ℝ 2 ψ)
    (hbd : ∀ m ≤ 2, ∀ x : NsEuc2, ‖iteratedFDeriv ℝ m ψ x‖ ≤ M) :
    Differentiable ℝ ψ ∧ (∀ x, ‖fderiv ℝ ψ x‖ ≤ M) ∧
      LipschitzWith M.toNNReal (fderiv ℝ ψ) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ ψ) := hcd.fderiv_right (by norm_num)
  have hlip : LipschitzWith M.toNNReal (fderiv ℝ ψ) := by
    refine lipschitzWith_of_nnNorm_fderiv_le (h1.differentiable one_ne_zero) fun x ↦ ?_
    change ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ (M.toNNReal : ℝ)
    rw [Real.coe_toNNReal M hM, ← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hbd 2 le_rfl x
  refine ⟨hcd.differentiable (by norm_num), fun x ↦ ?_, hlip⟩
  simpa [norm_iteratedFDeriv_one] using hbd 1 (by omega) x

theorem lipschitzWith_of_fderiv_bound {ψ : NsEuc2 → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hdiff : Differentiable ℝ ψ) (hbd : ∀ x, ‖fderiv ℝ ψ x‖ ≤ M) :
    ∀ a b : NsEuc2, |ψ a - ψ b| ≤ M * ‖a - b‖ := by
  have hlip : LipschitzWith M.toNNReal ψ :=
    lipschitzWith_of_nnNorm_fderiv_le hdiff fun x ↦ by
      change ‖fderiv ℝ ψ x‖ ≤ (M.toNNReal : ℝ)
      rw [Real.coe_toNNReal M hM]; exact hbd x
  intro a b
  simpa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal M hM] using hlip.dist_le_mul a b

end ChartFlattening

section GraphDivergenceAndMeasure

/-- Surface area Jacobian $\sqrt{1 + \|\nabla\psi(y')\|^2}$ on a boundary graph chart. -/
noncomputable def chartSurfaceJacobian (C : BoundaryGraphChart 3) (y' : NsEuc2) : ℝ :=
  Real.sqrt (1 + ‖gradient C.profile y'‖ ^ 2)

theorem chartSurfaceJacobian_def (C : BoundaryGraphChart 3) :
    chartSurfaceJacobian C = fun y' ↦ Real.sqrt (1 + ‖gradient C.profile y'‖ ^ 2) := rfl

theorem chartSurfaceJacobian_apply (C : BoundaryGraphChart 3) (y' : NsEuc2) :
    chartSurfaceJacobian C y' = Real.sqrt (1 + ‖gradient C.profile y'‖ ^ 2) := rfl

theorem one_le_chartSurfaceJacobian (C : BoundaryGraphChart 3) (y' : NsEuc2) :
    1 ≤ chartSurfaceJacobian C y' := by
  rw [chartSurfaceJacobian_apply]
  have h1 : (1 : ℝ) ≤ 1 + ‖gradient C.profile y'‖ ^ 2 := by
    linarith [sq_nonneg ‖gradient C.profile y'‖]
  exact Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt h1)

theorem chartSurfaceJacobian_pos (C : BoundaryGraphChart 3) (y' : NsEuc2) :
    0 < chartSurfaceJacobian C y' :=
  zero_lt_one.trans_le (one_le_chartSurfaceJacobian C y')

theorem chartSurfaceJacobian_le (C : BoundaryGraphChart 3) {M : ℝ}
    (hM : ∀ y', ‖fderiv ℝ C.profile y'‖ ≤ M) (y' : NsEuc2) :
    chartSurfaceJacobian C y' ≤ Real.sqrt (1 + M ^ 2) := by
  rw [chartSurfaceJacobian_apply]
  apply Real.sqrt_le_sqrt
  have hgn : ‖gradient C.profile y'‖ = ‖fderiv ℝ C.profile y'‖ := by
    simp [gradient]
  rw [hgn]
  have hsq : ‖fderiv ℝ C.profile y'‖ ^ 2 ≤ M ^ 2 :=
    sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans (hM y')) |>.mpr (hM y')
  linarith

/-- Outward unit normal on the graph patch $\{y_2 > \psi(y')\}$ pulled back to physical space:
$Q^{-1}((\nabla\psi(y'), -1) / \sqrt{1 + \|\nabla\psi(y')\|^2})$. -/
noncomputable def nsChartOutNormal (C : BoundaryGraphChart 3) (y' : NsEuc2) : Euclid3 :=
  C.rotation.symm ((chartSurfaceJacobian C y')⁻¹ •
    @euclideanSplitJoin 3 (gradient C.profile y') (-1))

theorem chartOutwardNormal_def (C : BoundaryGraphChart 3) :
    nsChartOutNormal C = fun y' ↦ C.rotation.symm ((chartSurfaceJacobian C y')⁻¹ •
      @euclideanSplitJoin 3 (gradient C.profile y') (-1)) := rfl

theorem norm_nsChartOutNormal (C : BoundaryGraphChart 3) (y' : NsEuc2) :
    ‖nsChartOutNormal C y'‖ = 1 := by
  rw [nsChartOutNormal, C.rotation.symm.norm_map, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (chartSurfaceJacobian_pos C y').le)]
  have hJ :
      ‖@euclideanSplitJoin 3 (gradient C.profile y') (-1)‖ = chartSurfaceJacobian C y' := by
    rw [chartSurfaceJacobian_apply, ← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity), norm_sq_euclideanSplitJoin (by omega : 0 < 3)]
    ring
  rw [hJ, inv_mul_cancel₀ (chartSurfaceJacobian_pos C y').ne']

/-- Local surface measure on the graph patch `chartGraphMap C '' ball 0 r₀` given by pushing
forward $\sqrt{1 + \|\nabla\psi(y')\|^2}\,dy'$. -/
noncomputable def chartGraphMeasure (C : BoundaryGraphChart 3) (r₀ : ℝ) : Measure Euclid3 :=
  Measure.map (chartGraphMap C)
    ((volume.restrict (ball (0 : NsEuc2) r₀)).withDensity
      (fun y' ↦ ENNReal.ofReal (chartSurfaceJacobian C y')))

theorem chartGraphMeasure_def (C : BoundaryGraphChart 3) (r₀ : ℝ) :
    chartGraphMeasure C r₀ = Measure.map (chartGraphMap C)
      ((volume.restrict (ball (0 : NsEuc2) r₀)).withDensity
        (fun y' ↦ ENNReal.ofReal (chartSurfaceJacobian C y'))) := rfl

private lemma fderivDiv_eq_tr_ns {F : Euclid3 → Euclid3} (hF : Differentiable ℝ F)
    (x : Euclid3) :
    fderivDivergence F x = LinearMap.trace ℝ Euclid3 (fderiv ℝ F x).toLinearMap := by
  rw [fderivDivergence_apply,
    LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.trace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let pj : Euclid3 →L[ℝ] ℝ := EuclideanSpace.proj j
  have hproj : HasFDerivAt (fun y : Euclid3 ↦ F y j) (pj.comp (fderiv ℝ F x)) x :=
    pj.hasFDerivAt.comp x (hF x).hasFDerivAt
  rw [hproj.fderiv]
  simp [pj, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr, LinearMap.toMatrix_apply]

/-- Orthogonal invariance of `fderivDivergence`. -/
private lemma fderivDivergence_conj_isometry (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3) (c : Euclid3)
    {F : Euclid3 → Euclid3} (hF : Differentiable ℝ F) (y : Euclid3) :
    fderivDivergence (fun z ↦ Q (F (c + Q.symm z))) y = fderivDivergence F (c + Q.symm y) := by
  let G : Euclid3 → Euclid3 := fun z ↦ Q (F (c + Q.symm z))
  have hG_at : ∀ z, HasFDerivAt G
      (Q.toContinuousLinearMap.comp ((fderiv ℝ F (c + Q.symm z)).comp
        Q.symm.toContinuousLinearMap)) z := fun z ↦ by
    have haff : HasFDerivAt (fun w : Euclid3 ↦ c + Q.symm w)
        Q.symm.toContinuousLinearMap z :=
      Q.symm.toContinuousLinearMap.hasFDerivAt.const_add c
    exact Q.toContinuousLinearMap.hasFDerivAt.comp z ((hF _).hasFDerivAt.comp z haff)
  have hG_diff : Differentiable ℝ G := fun z ↦ (hG_at z).differentiableAt
  rw [fderivDiv_eq_tr_ns hG_diff y, fderivDiv_eq_tr_ns hF _, (hG_at y).fderiv]
  change LinearMap.trace ℝ Euclid3
    (((Q.toLinearEquiv : Euclid3 →ₗ[ℝ] Euclid3) : Module.End ℝ Euclid3) *
      ((fderiv ℝ F (c + Q.symm y)).toLinearMap : Module.End ℝ Euclid3) *
      ((Q.symm.toLinearEquiv : Euclid3 →ₗ[ℝ] Euclid3) : Module.End ℝ Euclid3)) = _
  rw [LinearMap.trace_mul_cycle]
  have hinv : ((Q.symm.toLinearEquiv : Euclid3 →ₗ[ℝ] Euclid3) : Module.End ℝ Euclid3) *
      ((Q.toLinearEquiv : Euclid3 →ₗ[ℝ] Euclid3) : Module.End ℝ Euclid3) = 1 := by
    ext v; simp
  rw [hinv, one_mul]

private lemma integral_deriv_compactSupport {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hs : HasCompactSupport g) : ∫ t : ℝ, deriv g t = 0 := by
  obtain ⟨R, hR⟩ := hs.isBounded.subset_closedBall (0 : ℝ)
  have hR0 : 0 < max R 0 + 1 := by positivity
  set A : ℝ := max R 0 + 1
  have hzero : ∀ t, A ≤ |t| → g t = 0 := fun t ht ↦ by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hle : |t| ≤ R := by simpa [mem_closedBall, Real.dist_eq] using hR hmem
    linarith [le_max_left R 0]
  have hd_zero : ∀ t, t ∉ Icc (-A) A → deriv g t = 0 := fun t ht ↦ by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hts : t ∈ tsupport g := tsupport_deriv_subset hmem
    have hle : |t| ≤ R := by simpa [mem_closedBall, Real.dist_eq] using hR hts
    exact ht ⟨by linarith [abs_le.mp hle, le_max_left R 0],
      by linarith [abs_le.mp hle, le_max_left R 0]⟩
  have heq : ∫ t : ℝ, deriv g t = ∫ t in (-A)..A, deriv g t := by
    rw [intervalIntegral.integral_of_le (by linarith : -A ≤ A),
      ← integral_Icc_eq_integral_Ioc]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero hd_zero).symm
  rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ (hg.differentiable one_ne_zero t).hasDerivAt)
    ((hg.continuous_deriv le_rfl).intervalIntegrable _ _)]
  rw [hzero A (by rw [abs_of_pos hR0]), hzero (-A) (by rw [abs_neg, abs_of_pos hR0]), sub_self]

private lemma setIntegral_Ioi_deriv_compactSupport {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hs : HasCompactSupport g) : ∫ t in Ioi (0 : ℝ), deriv g t = -g 0 := by
  obtain ⟨R, hR⟩ := hs.isBounded.subset_closedBall (0 : ℝ)
  set A : ℝ := max R 0 + 1
  have hA : 0 < A := by positivity
  have hzeroA : g A = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hle : |A| ≤ R := by simpa [mem_closedBall, Real.dist_eq] using hR hmem
    rw [abs_of_pos hA] at hle
    linarith [le_max_left R 0]
  have hd_zero : ∀ t ∈ Ioi (0 : ℝ), t ∉ Ioc 0 A → deriv g t = 0 := fun t ht hnot ↦ by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hle : |t| ≤ R := by
      simpa [mem_closedBall, Real.dist_eq] using hR (tsupport_deriv_subset hmem)
    have ht_gt : A < t := lt_of_not_ge fun hle' ↦ hnot ⟨ht, hle'⟩
    rw [abs_of_pos ht] at hle
    linarith [le_max_left R 0]
  have heq : ∫ t in Ioi (0 : ℝ), deriv g t = ∫ t in (0 : ℝ)..A, deriv g t := by
    rw [intervalIntegral.integral_of_le hA.le]
    exact setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
      Ioc_subset_Ioi_self (Eventually.of_forall fun t ht ↦ hd_zero t ht.1 ht.2)
  rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ (hg.differentiable one_ne_zero t).hasDerivAt)
    ((hg.continuous_deriv le_rfl).intervalIntegrable _ _), hzeroA, zero_sub]

/-- Divergence theorem on the open upper half-space $\{y \in \mathbb{R}^3 : y_2 > 0\}$ for a $C^1$
compactly supported vector field $H$. -/
private lemma setIntegral_halfSpace_fderivDivergence {H : Euclid3 → Euclid3}
    (hH : ContDiff ℝ 1 H) (hs : HasCompactSupport H) :
    ∫ y in {y : Euclid3 | 0 < y 2}, fderivDivergence H y =
      -∫ y' : NsEuc2, H (@euclideanSplitJoin 3 y' 0) 2 := by
  have hdiff := hH.differentiable one_ne_zero
  have hdiv_sum : ∀ y, fderivDivergence H y =
      ∑ j : Fin 3, fderiv ℝ (fun z ↦ H z j) y (EuclideanSpace.single j 1) :=
    fderivDivergence_apply H
  have hcd_coord : ∀ j : Fin 3, ContDiff ℝ 1 (fun z : Euclid3 ↦ H z j) := fun j ↦ by
    let pj : Euclid3 →L[ℝ] ℝ := EuclideanSpace.proj j
    exact pj.contDiff.comp hH
  have hint_j : ∀ j : Fin 3, IntegrableOn
      (fun y : Euclid3 ↦ fderiv ℝ (fun z ↦ H z j) y (EuclideanSpace.single j 1))
      {y : Euclid3 | 0 < y 2} volume := fun j ↦ by
    have hcont : Continuous (fun y : Euclid3 ↦
        fderiv ℝ (fun z ↦ H z j) y (EuclideanSpace.single j 1)) :=
      ((hcd_coord j).continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hsupp : HasCompactSupport (fun y : Euclid3 ↦
        fderiv ℝ (fun z ↦ H z j) y (EuclideanSpace.single j 1)) := by
      refine HasCompactSupport.of_support_subset_isCompact hs.isCompact fun y hy ↦ ?_
      rw [Function.mem_support] at hy
      by_contra hnot
      apply hy
      have hev : (fun z : Euclid3 ↦ H z j) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport H).isOpen_compl.mem_nhds hnot] with z hz
        simp [image_eq_zero_of_notMem_tsupport hz]
      simp [hev.fderiv_eq]
    exact (hcont.integrable_of_hasCompactSupport hsupp).integrableOn
  simp_rw [hdiv_sum]
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint_j j, Fin.sum_univ_three]
  -- Use `nsSplit3Equiv` to identify `ℝ × NsEuc2` with `Euclid3`, preserving volume.
  let splitMap : ℝ × NsEuc2 → Euclid3 := fun p ↦ @euclideanSplitJoin 3 p.2 p.1
  have hmp_split : MeasurePreserving splitMap
      (Measure.prod (volume : Measure ℝ) (volume : Measure NsEuc2))
      (volume : Measure Euclid3) :=
    (nsSplit3Equiv.symm.measurePreserving).comp
      (WithLp.volume_preserving_toLp (U := ℝ) (V := NsEuc2))
  have hemb_split : MeasurableEmbedding splitMap :=
    ((WithLp.homeomorphProd 2 ℝ NsEuc2).symm.trans
      nsSplit3Equiv.symm.toHomeomorph).measurableEmbedding
  have hpre : splitMap ⁻¹' {y : Euclid3 | 0 < y 2} =
      Ioi (0 : ℝ) ×ˢ (univ : Set NsEuc2) := by
    ext ⟨t, y'⟩; simp [splitMap]
  have hmeas_set : MeasurableSet ({y : Euclid3 | 0 < y 2} : Set Euclid3) :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 3)).continuous).measurableSet
  -- Term 2: integrate over `t ∈ Ioi 0` first using Fubini.
  have hterm2 : ∫ y in {y : Euclid3 | 0 < y 2},
      fderiv ℝ (fun z ↦ H z 2) y (EuclideanSpace.single 2 1) =
      -∫ y' : NsEuc2, H (@euclideanSplitJoin 3 y' 0) 2 := by
    let f2 : Euclid3 → ℝ := fun y ↦ fderiv ℝ (fun z ↦ H z 2) y (EuclideanSpace.single 2 1)
    have hchg := hmp_split.setIntegral_preimage_emb hemb_split f2 {y : Euclid3 | 0 < y 2}
    change ∫ y in {y : Euclid3 | 0 < y 2}, f2 y = _
    rw [← hchg, hpre, ← Measure.prod_restrict, Measure.restrict_univ]
    have hint_prod : Integrable (fun p : ℝ × NsEuc2 ↦ f2 (splitMap p))
        ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
      have hi := (hmp_split.restrict_preimage hmeas_set).integrable_comp_of_integrable (hint_j 2)
      rw [hpre, ← Measure.prod_restrict, Measure.restrict_univ] at hi
      exact hi
    rw [integral_prod_symm _ hint_prod]
    have hslice : ∀ y' : NsEuc2,
        ∫ t in Ioi (0 : ℝ), f2 (@euclideanSplitJoin 3 y' t) =
          -H (@euclideanSplitJoin 3 y' 0) 2 := fun y' ↦ by
      let g : ℝ → ℝ := fun t ↦ H (@euclideanSplitJoin 3 y' t) 2
      have hcurve : ContDiff ℝ 1 (fun t : ℝ ↦ @euclideanSplitJoin 3 y' t) := by
        have : (fun t : ℝ ↦ @euclideanSplitJoin 3 y' t) =
            fun t ↦ @euclideanSplitJoin 3 y' 0 + t • e2V := by
          ext t i; fin_cases i <;> simp
        rw [this]
        exact contDiff_const.add (contDiff_id.smul contDiff_const)
      have hg : ContDiff ℝ 1 g := (hcd_coord 2).comp hcurve
      have hgs : HasCompactSupport g := by
        refine HasCompactSupport.of_support_subset_isCompact
          (isCompact_closedBall (0 : ℝ) (sSup (norm '' tsupport H) + 1)) fun t ht ↦ ?_
        rw [Function.mem_support] at ht
        have hm : @euclideanSplitJoin 3 y' t ∈ tsupport H := by
          by_contra hnot
          exact ht (by simp [g, image_eq_zero_of_notMem_tsupport hnot])
        rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
        have hle1 : |t| ≤ ‖@euclideanSplitJoin 3 y' t‖ := by
          simpa using PiLp.norm_apply_le (@euclideanSplitJoin 3 y' t) 2
        have hle2 : ‖@euclideanSplitJoin 3 y' t‖ ≤ sSup (norm '' tsupport H) :=
          le_csSup (hs.isCompact.image continuous_norm).bddAbove ⟨_, hm, rfl⟩
        linarith
      have hderiv_eq : ∀ t : ℝ, f2 (@euclideanSplitJoin 3 y' t) = deriv g t := fun t ↦ by
        have hc : HasDerivAt (fun s : ℝ ↦ @euclideanSplitJoin 3 y' s) e2V t := by
          have : (fun s : ℝ ↦ @euclideanSplitJoin 3 y' s) =
              fun s ↦ @euclideanSplitJoin 3 y' 0 + s • e2V := by
            ext s i; fin_cases i <;> simp
          rw [this]
          simpa using ((hasDerivAt_id t).smul_const e2V).const_add (@euclideanSplitJoin 3 y' 0)
        let p2 : Euclid3 →L[ℝ] ℝ := EuclideanSpace.proj 2
        have hdiff2 : DifferentiableAt ℝ (fun z ↦ H z 2) (@euclideanSplitJoin 3 y' t) :=
          p2.differentiableAt.comp _ (hdiff _)
        have hcomp : HasDerivAt g
            (fderiv ℝ (fun z ↦ H z 2) (@euclideanSplitJoin 3 y' t) e2V) t :=
          hdiff2.hasFDerivAt.comp_hasDerivAt t hc
        exact hcomp.deriv.symm
      simp_rw [hderiv_eq]
      exact setIntegral_Ioi_deriv_compactSupport hg hgs
    simp_rw [splitMap, hslice, integral_neg]
  -- Terms 0 and 1 vanish by integrating along the 0th or 1st coordinate over all of ℝ.
  have hterm_tang : ∀ k : Fin 2,
      ∫ y in {y : Euclid3 | 0 < y 2},
        fderiv ℝ (fun z ↦ H z ⟨k.val, by omega⟩) y
          (EuclideanSpace.single ⟨k.val, by omega⟩ 1) = 0 := by
    intro k
    let j : Fin 3 := ⟨k.val, by omega⟩
    let fk : Euclid3 → ℝ := fun y ↦ fderiv ℝ (fun z ↦ H z j) y (EuclideanSpace.single j 1)
    have hchg := hmp_split.setIntegral_preimage_emb hemb_split fk {y : Euclid3 | 0 < y 2}
    change ∫ y in {y : Euclid3 | 0 < y 2}, fk y = 0
    rw [← hchg, hpre, ← Measure.prod_restrict, Measure.restrict_univ]
    have hint_prod : Integrable (fun p : ℝ × NsEuc2 ↦ fk (splitMap p))
        ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
      have hi := (hmp_split.restrict_preimage hmeas_set).integrable_comp_of_integrable (hint_j j)
      rw [hpre, ← Measure.prod_restrict, Measure.restrict_univ] at hi
      exact hi
    rw [integral_prod _ hint_prod]
    have hinner : ∀ t : ℝ, ∫ y' : NsEuc2, fk (@euclideanSplitJoin 3 y' t) = 0 := fun t ↦ by
      let e2 : ℝ × ℝ → NsEuc2 := fun p ↦
        WithLp.toLp 2 (fun i : Fin 2 ↦ if i = k then p.1 else p.2)
      let equiv2 : NsEuc2 ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ) := LinearIsometryEquiv.ofBounds
        { toFun := fun y' ↦ WithLp.toLp 2 (y' k, y' ⟨1 - k.val, by omega⟩)
          invFun := fun p ↦ e2 (WithLp.ofLp p)
          left_inv := fun y' ↦ by ext i; fin_cases k <;> fin_cases i <;> simp [e2]
          right_inv := fun p ↦ by
            apply WithLp.ofLp_injective
            ext <;> fin_cases k <;> simp [e2]
          map_add' := fun a b ↦ by
            apply WithLp.ofLp_injective
            ext <;> simp
          map_smul' := fun c a ↦ by
            apply WithLp.ofLp_injective
            ext <;> simp }
        (fun y' ↦ by
          rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
          change ‖WithLp.toLp 2 (y' k, y' ⟨1 - k.val, by omega⟩)‖ ^ 2 ≤ ‖y'‖ ^ 2
          rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          fin_cases k <;> simp [Real.norm_eq_abs, sq_abs]; linarith)
        (fun p ↦ by
          rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
          change ‖e2 (WithLp.ofLp p)‖ ^ 2 ≤
            ‖(WithLp.ofLp p).1‖ ^ 2 + ‖(WithLp.ofLp p).2‖ ^ 2
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          fin_cases k <;> simp [e2, Real.norm_eq_abs, sq_abs]; linarith)
      have he2_mp : MeasurePreserving e2 (volume.prod volume) (volume : Measure NsEuc2) :=
        equiv2.symm.measurePreserving.comp
          (WithLp.volume_preserving_toLp (U := ℝ) (V := ℝ))
      have he2_emb : MeasurableEmbedding e2 :=
        ((WithLp.homeomorphProd 2 ℝ ℝ).symm.trans equiv2.symm.toHomeomorph).measurableEmbedding
      rw [← he2_mp.integral_comp he2_emb (g := fun y' ↦ fk (@euclideanSplitJoin 3 y' t))]
      have hcont_fk : Continuous (fun y' : NsEuc2 ↦ fk (@euclideanSplitJoin 3 y' t)) := by
        have hcurve : Continuous (fun y' : NsEuc2 ↦ @euclideanSplitJoin 3 y' t) := by
          have : (fun y' : NsEuc2 ↦ @euclideanSplitJoin 3 y' t) =
              fun y' ↦ nsSplit3Equiv.symm (WithLp.toLp 2 (t, y')) := rfl
          rw [this]
          exact nsSplit3Equiv.symm.continuous.comp
            ((WithLp.homeomorphProd 2 ℝ NsEuc2).symm.continuous.comp
              (continuous_const.prodMk continuous_id))
        exact (((hcd_coord j).continuous_fderiv one_ne_zero).clm_apply continuous_const).comp
          hcurve
      have hsupp_fk : HasCompactSupport (fun y' : NsEuc2 ↦ fk (@euclideanSplitJoin 3 y' t)) := by
        refine HasCompactSupport.of_support_subset_isCompact
          (isCompact_closedBall (0 : NsEuc2) (sSup (norm '' tsupport H) + 1)) fun y' hy' ↦ ?_
        rw [Function.mem_support] at hy'
        have hm : @euclideanSplitJoin 3 y' t ∈ tsupport H := by
          by_contra hnot
          apply hy'
          have hev : (fun z : Euclid3 ↦ H z j) =ᶠ[𝓝 (@euclideanSplitJoin 3 y' t)]
              fun _ ↦ 0 := by
            filter_upwards [(isClosed_tsupport H).isOpen_compl.mem_nhds hnot] with z hz
            simp [image_eq_zero_of_notMem_tsupport hz]
          simp [fk, hev.fderiv_eq]
        rw [mem_closedBall_zero_iff]
        have h1 : ‖y'‖ ≤ ‖@euclideanSplitJoin 3 y' t‖ := by
          simpa using norm_tangentialCoord_le (@euclideanSplitJoin 3 y' t)
        have h2 : ‖@euclideanSplitJoin 3 y' t‖ ≤ sSup (norm '' tsupport H) :=
          le_csSup (hs.isCompact.image continuous_norm).bddAbove ⟨_, hm, rfl⟩
        linarith
      have hint_2 : Integrable (fun p : ℝ × ℝ ↦ fk (@euclideanSplitJoin 3 (e2 p) t))
          (volume.prod volume) :=
        he2_mp.integrable_comp_of_integrable (hcont_fk.integrable_of_hasCompactSupport hsupp_fk)
      rw [integral_prod_symm _ hint_2]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun s ↦ ?_)
      let g : ℝ → ℝ := fun r ↦ H (@euclideanSplitJoin 3 (e2 (r, s)) t) j
      have hline : (fun r : ℝ ↦ @euclideanSplitJoin 3 (e2 (r, s)) t) =
          fun r ↦ @euclideanSplitJoin 3 (e2 (0, s)) t + r • EuclideanSpace.single j 1 := by
        ext r i; fin_cases k <;> fin_cases i <;> simp [e2, j]
      have hg : ContDiff ℝ 1 g := (hcd_coord j).comp
        (by rw [hline]; exact contDiff_const.add (contDiff_id.smul contDiff_const))
      have hgs : HasCompactSupport g := by
        refine HasCompactSupport.of_support_subset_isCompact
          (isCompact_closedBall (0 : ℝ) (sSup (norm '' tsupport H) + 1)) fun r hr ↦ ?_
        rw [Function.mem_support] at hr
        have hm : @euclideanSplitJoin 3 (e2 (r, s)) t ∈ tsupport H := by
          by_contra hnot
          exact hr (by simp [g, image_eq_zero_of_notMem_tsupport hnot])
        rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
        have hle1 : |r| ≤ ‖@euclideanSplitJoin 3 (e2 (r, s)) t‖ := by
          have hj : (@euclideanSplitJoin 3 (e2 (r, s)) t) j = r := by fin_cases k <;> simp [e2, j]
          have hle := PiLp.norm_apply_le (@euclideanSplitJoin 3 (e2 (r, s)) t) j
          rwa [hj, Real.norm_eq_abs] at hle
        have hle2 : ‖@euclideanSplitJoin 3 (e2 (r, s)) t‖ ≤ sSup (norm '' tsupport H) :=
          le_csSup (hs.isCompact.image continuous_norm).bddAbove ⟨_, hm, rfl⟩
        linarith
      have hderiv_eq : ∀ r : ℝ,
          fk (@euclideanSplitJoin 3 (e2 (r, s)) t) = deriv g r := fun r ↦ by
        have hc : HasDerivAt (fun u : ℝ ↦ @euclideanSplitJoin 3 (e2 (u, s)) t)
            (EuclideanSpace.single j 1) r := by
          rw [hline]
          simpa using ((hasDerivAt_id r).smul_const (EuclideanSpace.single j 1)).const_add
            (@euclideanSplitJoin 3 (e2 (0, s)) t)
        let pj : Euclid3 →L[ℝ] ℝ := EuclideanSpace.proj j
        have hdiffj : DifferentiableAt ℝ (fun z ↦ H z j)
            (@euclideanSplitJoin 3 (e2 (r, s)) t) :=
          pj.differentiableAt.comp _ (hdiff _)
        have hcomp := hdiffj.hasFDerivAt.comp_hasDerivAt r hc
        exact hcomp.deriv.symm
      simp_rw [hderiv_eq]
      exact integral_deriv_compactSupport hg hgs
    simp [splitMap, hinner]
  have ht0 := hterm_tang 0
  have ht1 := hterm_tang 1
  change ∫ y in {y : Euclid3 | 0 < y 2},
      fderiv ℝ (fun z ↦ H z 0) y (EuclideanSpace.single 0 1) = 0 at ht0
  change ∫ y in {y : Euclid3 | 0 < y 2},
      fderiv ℝ (fun z ↦ H z 1) y (EuclideanSpace.single 1 1) = 0 at ht1
  rw [ht0, ht1, hterm2, zero_add, zero_add]

/-- Local divergence identity on a $C^2$ graph chart cylinder: for every $C^1$ vector field $F$
compactly supported inside `chartUnflatten C '' flatCylinder r₀`,
`∫_{Ω} div F = ∫_{ball 0 r₀} ⟪F (G_C y'), ν_C y'⟫ * J_C y'`. -/
theorem setIntegral_fderivDivergence_eq_chartGraph {Ω : Set Euclid3} (hΩ : IsOpen Ω)
    {r₀ M : ℝ} (C : BoundaryGraphChart 3) (hM : 0 ≤ M) (h0 : C.profile 0 = 0)
    (hcd : ContDiff ℝ 2 C.profile)
    (hbd : ∀ m ≤ 2, ∀ y' : NsEuc2, ‖iteratedFDeriv ℝ m C.profile y'‖ ≤ M)
    (hmatch : C.MatchesCylinder r₀ M Ω)
    {F : Euclid3 → Euclid3} (hF : ContDiff ℝ 1 F) (hFs : HasCompactSupport F)
    (hFsub : tsupport F ⊆ chartUnflatten C '' flatCylinder r₀) :
    ∫ x in Ω, fderivDivergence F x =
      ∫ y' in ball (0 : NsEuc2) r₀,
        ⟪F (chartGraphMap C y'), nsChartOutNormal C y'⟫_ℝ * chartSurfaceJacobian C y' := by
  have ⟨hψ_diff, hψ_bd, _⟩ := fderiv_bounds_of_c20 hM hcd hbd
  have hlip := lipschitzWith_of_fderiv_bound hM hψ_diff hψ_bd
  -- Pull back `F` by the rigid motion `C.fromCoord` to `F̃`.
  let Ftilde : Euclid3 → Euclid3 := fun y ↦ C.rotation (F (C.fromCoord y))
  have hFtilde_cd : ContDiff ℝ 1 Ftilde := by
    have hfrom : ContDiff ℝ 1 C.fromCoord := by
      rw [BoundaryGraphChart.fromCoord_def]
      exact contDiff_const.add C.rotation.symm.contDiff
    exact C.rotation.contDiff.comp (hF.comp hfrom)
  have hFtilde_diff := hFtilde_cd.differentiable one_ne_zero
  -- Define the shear-pulled vector field `H` on flat coordinates `w = (w', t)`.
  let shear : Euclid3 → Euclid3 := fun w ↦ w + C.profile (tangentialCoord w) • e2V
  have hshear_cd : ContDiff ℝ 2 shear :=
    contDiff_id.add ((hcd.comp tangentialCoordL.contDiff).smul contDiff_const)
  have hshear_diff := hshear_cd.differentiable (by norm_num)
  have hψ_grad_cd : ContDiff ℝ 1 (gradient C.profile) := by
    have : gradient C.profile = fun y' ↦ (InnerProductSpace.toDual ℝ NsEuc2).symm
        (fderiv ℝ C.profile y') := rfl
    rw [this]
    exact (InnerProductSpace.toDual ℝ NsEuc2).symm.contDiff.comp (hcd.fderiv_right (by norm_num))
  let H : Euclid3 → Euclid3 := fun w ↦
    let v := Ftilde (shear w)
    v - (gradient C.profile (tangentialCoord w) 0 * v 0 +
      gradient C.profile (tangentialCoord w) 1 * v 1) • e2V
  have hH_cd : ContDiff ℝ 1 H := by
    have hv : ContDiff ℝ 1 (fun w ↦ Ftilde (shear w)) :=
      hFtilde_cd.comp (hshear_cd.of_le (by norm_num))
    let q0 : NsEuc2 →L[ℝ] ℝ := EuclideanSpace.proj 0
    let q1 : NsEuc2 →L[ℝ] ℝ := EuclideanSpace.proj 1
    let p0 : Euclid3 →L[ℝ] ℝ := EuclideanSpace.proj 0
    let p1 : Euclid3 →L[ℝ] ℝ := EuclideanSpace.proj 1
    have hg0 : ContDiff ℝ 1 (fun w : Euclid3 ↦ gradient C.profile (tangentialCoord w) 0) :=
      q0.contDiff.comp (hψ_grad_cd.comp tangentialCoordL.contDiff)
    have hg1 : ContDiff ℝ 1 (fun w : Euclid3 ↦ gradient C.profile (tangentialCoord w) 1) :=
      q1.contDiff.comp (hψ_grad_cd.comp tangentialCoordL.contDiff)
    have hv0 : ContDiff ℝ 1 (fun w : Euclid3 ↦ Ftilde (shear w) 0) := p0.contDiff.comp hv
    have hv1 : ContDiff ℝ 1 (fun w : Euclid3 ↦ Ftilde (shear w) 1) := p1.contDiff.comp hv
    exact hv.sub (((hg0.mul hv0).add (hg1.mul hv1)).smul contDiff_const)
  have hflat_cont : Continuous (chartFlatten C) := (contDiff_chartFlatten C hcd).continuous
  have hH_supp : HasCompactSupport H := by
    have hK_flat : IsCompact (chartFlatten C '' tsupport F) := hFs.isCompact.image hflat_cont
    refine HasCompactSupport.of_support_subset_isCompact hK_flat fun w hw ↦ ?_
    rw [Function.mem_support] at hw
    by_contra hnot
    apply hw
    have hnotF : chartUnflatten C w ∉ tsupport F := fun hm ↦
      hnot ⟨chartUnflatten C w, hm, chartFlatten_chartUnflatten C w⟩
    have hF0 : F (chartUnflatten C w) = 0 := image_eq_zero_of_notMem_tsupport hnotF
    have hFt0 : Ftilde (shear w) = 0 := by
      simp [Ftilde, shear, ← chartUnflatten_apply, hF0]
    simp [H, hFt0]
  have hH_tsupp : tsupport H ⊆ flatCylinder r₀ := by
    have hsub1 : Function.support H ⊆ chartFlatten C '' tsupport F := fun w hw ↦ by
      rw [Function.mem_support] at hw
      by_contra hnot
      apply hw
      have hnotF : chartUnflatten C w ∉ tsupport F := fun hm ↦
        hnot ⟨chartUnflatten C w, hm, chartFlatten_chartUnflatten C w⟩
      have hF0 : F (chartUnflatten C w) = 0 := image_eq_zero_of_notMem_tsupport hnotF
      have hFt0 : Ftilde (shear w) = 0 := by
        simp [Ftilde, shear, ← chartUnflatten_apply, hF0]
      simp [H, hFt0]
    have hcl_sub : tsupport H ⊆ chartFlatten C '' tsupport F :=
      closure_minimal hsub1 (hFs.isCompact.image hflat_cont).isClosed
    refine hcl_sub.trans ?_
    rintro w ⟨x, hx, rfl⟩
    rcases hFsub hx with ⟨y, hy, rfl⟩
    simpa [chartFlatten_chartUnflatten] using hy
  -- Key algebraic identity: `fderivDivergence H w = fderivDivergence F (chartUnflatten C w)`.
  have hdiv_H : ∀ w : Euclid3,
      fderivDivergence H w = fderivDivergence F (chartUnflatten C w) := by
    intro w
    have h1 : fderivDivergence F (chartUnflatten C w) = fderivDivergence Ftilde (shear w) := by
      rw [chartUnflatten_apply, BoundaryGraphChart.fromCoord_apply]
      have hFt_eq : Ftilde = fun z ↦ C.rotation (F (C.center + C.rotation.symm z)) := by
        ext z; simp [Ftilde, BoundaryGraphChart.fromCoord_apply]
      rw [hFt_eq]
      exact (fderivDivergence_conj_isometry C.rotation C.center (hF.differentiable one_ne_zero)
        (shear w)).symm
    rw [h1, fderivDivergence_apply, fderivDivergence_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    have hsh_at : HasFDerivAt shear
        (ContinuousLinearMap.id ℝ Euclid3 +
          ((fderiv ℝ C.profile (tangentialCoord w)).comp tangentialCoordL).smulRight e2V)
        w := by
      have h1' : HasFDerivAt (fun z : Euclid3 ↦ C.profile (tangentialCoord z))
          ((fderiv ℝ C.profile (tangentialCoord w)).comp tangentialCoordL) w :=
        (hψ_diff (tangentialCoord w)).hasFDerivAt.comp w tangentialCoordL.hasFDerivAt
      exact (hasFDerivAt_id w).add (h1'.smul_const e2V)
    have hcoord_deriv : ∀ j : Fin 3, ∀ v : Euclid3,
        fderiv ℝ (fun z ↦ Ftilde (shear z) j) w v =
          fderiv ℝ (fun y ↦ Ftilde y j) (shear w) v +
            fderiv ℝ C.profile (tangentialCoord w) (tangentialCoord v) *
              fderiv ℝ (fun y ↦ Ftilde y j) (shear w) e2V := fun j v ↦ by
      let pj : Euclid3 →L[ℝ] ℝ := EuclideanSpace.proj j
      have hproj : HasFDerivAt (fun y : Euclid3 ↦ Ftilde y j)
          (pj.comp (fderiv ℝ Ftilde (shear w))) (shear w) :=
        pj.hasFDerivAt.comp (shear w) (hFtilde_diff (shear w)).hasFDerivAt
      have hc : HasFDerivAt (fun z ↦ Ftilde (shear z) j)
          ((pj.comp (fderiv ℝ Ftilde (shear w))).comp
            (ContinuousLinearMap.id ℝ Euclid3 +
              ((fderiv ℝ C.profile (tangentialCoord w)).comp tangentialCoordL).smulRight
                e2V)) w :=
        hproj.comp w hsh_at
      rw [hc.fderiv, ← hproj.fderiv]
      simp [map_smul, smul_eq_mul]
    have hH0 : (fun z ↦ H z 0) = fun z ↦ Ftilde (shear z) 0 := by ext z; simp [H]
    have hH1 : (fun z ↦ H z 1) = fun z ↦ Ftilde (shear z) 1 := by ext z; simp [H]
    have hH2 : (fun z ↦ H z 2) = fun z ↦ Ftilde (shear z) 2 -
        (gradient C.profile (tangentialCoord z) 0 * Ftilde (shear z) 0 +
         gradient C.profile (tangentialCoord z) 1 * Ftilde (shear z) 1) := by
      ext z; simp [H]
    have hg_coord : ∀ i : Fin 2, gradient C.profile (tangentialCoord w) i =
        fderiv ℝ C.profile (tangentialCoord w) (EuclideanSpace.single i 1) := fun i ↦ by
      have h := congrArg (fun L : NsEuc2 →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1))
        ((InnerProductSpace.toDual ℝ NsEuc2).apply_symm_apply
          (fderiv ℝ C.profile (tangentialCoord w)))
      change ⟪gradient C.profile (tangentialCoord w), EuclideanSpace.single i 1⟫_ℝ = _ at h
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at h
      fin_cases i <;> simpa using h
    have hg0 : gradient C.profile (tangentialCoord w) 0 =
        fderiv ℝ C.profile (tangentialCoord w)
          (tangentialCoord (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) := by
      have he : tangentialCoord (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) =
          EuclideanSpace.single (0 : Fin 2) 1 := by
        ext i; fin_cases i <;> simp
      rw [he, hg_coord 0]
    have hg1 : gradient C.profile (tangentialCoord w) 1 =
        fderiv ℝ C.profile (tangentialCoord w)
          (tangentialCoord (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) := by
      have he : tangentialCoord (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) =
          EuclideanSpace.single (1 : Fin 2) 1 := by
        ext i; fin_cases i <;> simp
      rw [he, hg_coord 1]
    -- In direction `e2V`, `tangentialCoord` is constant, so the gradient derivative vanishes.
    have hd_grad_e2 : ∀ i : Fin 2,
        fderiv ℝ (fun z : Euclid3 ↦ gradient C.profile (tangentialCoord z) i) w e2V = 0 := by
      intro i
      let qi : NsEuc2 →L[ℝ] ℝ := EuclideanSpace.proj i
      have hcomp : HasFDerivAt (fun z : Euclid3 ↦ gradient C.profile (tangentialCoord z) i)
          ((qi.comp (fderiv ℝ (gradient C.profile) (tangentialCoord w))).comp
            tangentialCoordL) w :=
        (qi.hasFDerivAt.comp (tangentialCoord w)
          (hψ_grad_cd.differentiable one_ne_zero (tangentialCoord w)).hasFDerivAt).comp w
          tangentialCoordL.hasFDerivAt
      rw [hcomp.fderiv]
      simp
    have hH2_e2 : fderiv ℝ (fun z ↦ H z 2) w e2V =
        fderiv ℝ (fun y ↦ Ftilde y 2) (shear w) e2V -
          (gradient C.profile (tangentialCoord w) 0 *
            fderiv ℝ (fun y ↦ Ftilde y 0) (shear w) e2V +
           gradient C.profile (tangentialCoord w) 1 *
            fderiv ℝ (fun y ↦ Ftilde y 1) (shear w) e2V) := by
      rw [hH2]
      have hdF : ∀ j : Fin 3, HasFDerivAt (fun z ↦ Ftilde (shear z) j)
          (fderiv ℝ (fun z ↦ Ftilde (shear z) j) w) w := fun j ↦ by
        let pj : Euclid3 →L[ℝ] ℝ := EuclideanSpace.proj j
        have hcomp := (hFtilde_diff (shear w)).comp w (hshear_diff w)
        exact (pj.differentiableAt.comp w hcomp).hasFDerivAt
      have hdG : ∀ i : Fin 2, HasFDerivAt (fun z ↦ gradient C.profile (tangentialCoord z) i)
          (fderiv ℝ (fun z ↦ gradient C.profile (tangentialCoord z) i) w) w := fun i ↦ by
        let qi : NsEuc2 →L[ℝ] ℝ := EuclideanSpace.proj i
        exact (qi.differentiableAt.comp w
          ((hψ_grad_cd.differentiable one_ne_zero (tangentialCoord w)).comp w
            tangentialCoordL.differentiableAt)).hasFDerivAt
      have hsub := (hdF 2).sub (((hdG 0).mul (hdF 0)).add ((hdG 1).mul (hdF 1)))
      have hfun_eq : (fun z ↦ Ftilde (shear z) 2 -
            (gradient C.profile (tangentialCoord z) 0 * Ftilde (shear z) 0 +
             gradient C.profile (tangentialCoord z) 1 * Ftilde (shear z) 1)) =
          (fun z ↦ Ftilde (shear z) 2) -
            (((fun z ↦ gradient C.profile (tangentialCoord z) 0) * fun z ↦ Ftilde (shear z) 0) +
             ((fun z ↦ gradient C.profile (tangentialCoord z) 1) *
                fun z ↦ Ftilde (shear z) 1)) :=
        rfl
      rw [hfun_eq, hsub.fderiv]
      simp only [FunLike.coe_sub, FunLike.coe_add, Pi.sub_apply, Pi.add_apply,
        smul_apply, smul_eq_mul, hd_grad_e2, mul_zero]
      rw [hcoord_deriv 2 e2V, hcoord_deriv 0 e2V, hcoord_deriv 1 e2V]
      simp
    rw [hH0, hH1, hcoord_deriv 0, hcoord_deriv 1, ← hg0, ← hg1]
    have he2_eq : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : Euclid3) = e2V := rfl
    rw [he2_eq, hH2_e2]
    ring
  -- Change of variables from `Ω` to `{w | 0 < w 2}` using `chartUnflatten C` (`|det| = 1`).
  have hchg : ∫ x in Ω, fderivDivergence F x =
      ∫ w in {w : Euclid3 | 0 < w 2}, fderivDivergence H w := by
    have hsupp_div : ∀ x,
        x ∉ chartUnflatten C '' flatCylinder r₀ → fderivDivergence F x = 0 := by
      intro x hx
      have hnot : x ∉ tsupport F := fun hm ↦ hx (hFsub hm)
      have hev : F =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport F).isOpen_compl.mem_nhds hnot] with z hz
        exact image_eq_zero_of_notMem_tsupport hz
      rw [fderivDivergence_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hevj : (fun y : Euclid3 ↦ F y j) =ᶠ[𝓝 x] 0 := hev.mono fun z hz ↦ by simp [hz]
      simp [hevj.fderiv_eq]
    have hset_eq : Ω ∩ (chartUnflatten C '' flatCylinder r₀) =
        chartUnflatten C '' ({w : Euclid3 | 0 < w 2} ∩ flatCylinder r₀) := by
      ext x; constructor
      · rintro ⟨hxΩ, ⟨w, hw, rfl⟩⟩
        exact ⟨w,
          ⟨(chartUnflatten_mem_iff_of_matchesCylinder C hM h0 hlip hmatch hw).1.mp hxΩ, hw⟩,
          rfl⟩
      · rintro ⟨w, ⟨hw2, hwf⟩, rfl⟩
        exact ⟨(chartUnflatten_mem_iff_of_matchesCylinder C hM h0 hlip hmatch hwf).1.mpr hw2,
          ⟨w, hwf, rfl⟩⟩
    have hopen_pos : IsOpen {w : Euclid3 | 0 < w 2} :=
      isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 3)).continuous
    have hmeas_cyl : MeasurableSet ({w : Euclid3 | 0 < w 2} ∩ flatCylinder r₀) :=
      (hopen_pos.inter (isOpen_flatCylinder r₀)).measurableSet
    have hl' : ∫ x in Ω, fderivDivergence F x =
        ∫ x in chartUnflatten C '' ({w : Euclid3 | 0 < w 2} ∩ flatCylinder r₀),
          fderivDivergence F x := by
      rw [← hset_eq]
      exact setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hΩ.measurableSet.nullMeasurableSet
        inter_subset_left
        (Eventually.of_forall fun x hx ↦ hsupp_div x fun hm ↦ hx.2 ⟨hx.1, hm⟩)
    have hfd_within : ∀ w ∈ {w : Euclid3 | 0 < w 2} ∩ flatCylinder r₀,
        HasFDerivWithinAt (chartUnflatten C) (fderiv ℝ (chartUnflatten C) w)
          ({w : Euclid3 | 0 < w 2} ∩ flatCylinder r₀) w := fun w _ ↦
      (hasFDerivAt_chartUnflatten C hψ_diff w).differentiableAt.hasFDerivAt.hasFDerivWithinAt
    rw [hl', integral_image_eq_integral_abs_det_fderiv_smul volume hmeas_cyl
      hfd_within (chartUnflatten_injective C).injOn]
    simp_rw [abs_det_fderiv_chartUnflatten C hψ_diff, one_smul, ← hdiv_H]
    symm
    exact setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hopen_pos.measurableSet.nullMeasurableSet
      inter_subset_left
      (Eventually.of_forall fun w hw ↦ by
        have hnot : w ∉ tsupport H := fun hm ↦ hw.2 ⟨hw.1, hH_tsupp hm⟩
        have hev : H =ᶠ[𝓝 w] 0 := by
          filter_upwards [(isClosed_tsupport H).isOpen_compl.mem_nhds hnot] with z hz
          exact image_eq_zero_of_notMem_tsupport hz
        rw [fderivDivergence_apply]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hevj : (fun y : Euclid3 ↦ H y j) =ᶠ[𝓝 w] 0 := hev.mono fun z hz ↦ by simp [hz]
        simp [hevj.fderiv_eq])
  rw [hchg, setIntegral_halfSpace_fderivDivergence hH_cd hH_supp]
  -- Identify `-H (y', 0) 2 = ⟪F (chartGraphMap C y'), nsChartOutNormal C y'⟫ * J_C y'`.
  have hpt : ∀ y' : NsEuc2,
      -(H (@euclideanSplitJoin 3 y' 0) 2) =
        ⟪F (chartGraphMap C y'), nsChartOutNormal C y'⟫_ℝ * chartSurfaceJacobian C y' := by
    intro y'
    have hsh0 : shear (@euclideanSplitJoin 3 y' 0) = @euclideanSplitJoin 3 y' (C.profile y') := by
      ext i; fin_cases i <;> simp [shear]
    have hFt_eq : Ftilde (shear (@euclideanSplitJoin 3 y' 0)) =
        C.rotation (F (chartGraphMap C y')) := by
      rw [hsh0, chartGraphMap_apply]
    have hJpos : 0 < chartSurfaceJacobian C y' := chartSurfaceJacobian_pos C y'
    have hinner :
        ⟪F (chartGraphMap C y'), nsChartOutNormal C y'⟫_ℝ * chartSurfaceJacobian C y' =
          ⟪C.rotation (F (chartGraphMap C y')),
            @euclideanSplitJoin 3 (gradient C.profile y') (-1)⟫_ℝ := by
      rw [nsChartOutNormal, ← C.rotation.inner_map_map, LinearIsometryEquiv.apply_symm_apply,
        inner_smul_right]
      field_simp [hJpos.ne']
    rw [hinner]
    simp only [H, hFt_eq, tangentialCoord_euclideanSplitJoin, PiLp.sub_apply, PiLp.smul_apply,
      e2Vec_apply, ↓reduceIte, smul_eq_mul, mul_one, neg_sub]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp
    ring
  rw [← integral_neg]
  simp_rw [hpt]
  symm
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y' hy' ↦ by
    have hnot : @euclideanSplitJoin 3 y' 0 ∉ flatCylinder r₀ := by
      rw [mem_flatCylinder]
      simp only [tangentialCoord_euclideanSplitJoin]
      simp only [mem_ball_zero_iff, not_lt] at hy'
      exact fun h ↦ absurd h.1 (not_lt.mpr hy')
    have hnotH : @euclideanSplitJoin 3 y' 0 ∉ tsupport H := fun hm ↦ hnot (hH_tsupp hm)
    have hH0 : H (@euclideanSplitJoin 3 y' 0) = 0 := image_eq_zero_of_notMem_tsupport hnotH
    rw [← hpt y', hH0]
    simp

end GraphDivergenceAndMeasure

end MeasureTheory
