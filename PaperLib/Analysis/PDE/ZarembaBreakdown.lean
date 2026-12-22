/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.IteratedGradient.Multilinear
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.Analysis.Sobolev.Wkp.Classical

/-!
# Planar Zaremba Mixed-Boundary `H²`-Regularity Breakdown

This module constructs a complete counterexample under standard Lean axioms demonstrating the
failure of global `W^{2,2}` elliptic shift regularity at a colliding mixed Dirichlet--Neumann
boundary junction point (the planar Zaremba singularity).

On the open upper half unit disk
`Ω_+ = {x ∈ ℝ² | ‖x‖ < 1 ∧ 0 < x₁}` (`PaperLib.Analysis.PDE.upperHalfUnitDisk`), the singular
harmonic mode `u_{1/2}(x) = √((‖x‖ + x₀) / 2)`
(`PaperLib.Analysis.PDE.mixedCollisionHarmonicMode`) coincides on the planar slit domain
`S = {x ∈ ℝ² | 0 < x₀ ∨ x₁ ≠ 0}` (`PaperLib.Analysis.PDE.planarSlitDomain`) with
`Re((x₀ + i x₁)^{1/2}) = r^{1/2} cos(θ / 2)`. It is `C^∞` and harmonic on `S` (hence on `Ω_+`
and across the open positive flat boundary arc), vanishes on the left flat boundary arc
`Γ_D = {x ∈ ℝ² | -1 < x₀ ≤ 0 ∧ x₁ = 0} ⊆ ∂Ω_+` (homogeneous Dirichlet condition), has vanishing
outward normal derivative `⟪∇ u_{1/2}(x), -e₁⟫ = 0` on the right flat boundary arc
`Γ_N = {x ∈ ℝ² | 0 < x₀ < 1 ∧ x₁ = 0} ⊆ ∂Ω_+` (homogeneous Neumann condition) meeting `Γ_D` at
`0 ∈ ∂Ω_+`, and satisfies the exact pointwise derivative identities
`‖∇ u_{1/2}(x)‖² = (1 / 4) ‖x‖⁻¹` and `‖D² u_{1/2}(x)‖² = (1 / 16) ‖x‖⁻³`.

By polar-coordinate integration on `Ω_+`
(`PaperLib.Analysis.PDE.integrableOn_rpow_upperHalfUnitDisk_iff`), the radial power `‖x‖^s` is
integrable on `Ω_+` if and only if `-2 < s`. Consequently, `u_{1/2}` and `∇ u_{1/2}` lie in
`L²(Ω_+)` and define a nonzero weak harmonic element
`mixedCollisionHarmonicW1p : W1p volume upperHalfUnitDisk 2`, whereas `D² u_{1/2} ∉ L²(Ω_+)`.
Via `Wkp.memLp_iteratedFDeriv_of_contDiffOn`, no second-order Sobolev lift
`U : Wkp volume upperHalfUnitDisk 2 2` can restrict to `mixedCollisionHarmonicW1p` under
`Wkp.lowerOrder 1`.

## Main definitions

* `PaperLib.Analysis.PDE.upperHalfUnitDisk`: the open upper half unit disk
  `Ω_+ = {x ∈ ℝ² | ‖x‖ < 1 ∧ 0 < x₁}`.
* `PaperLib.Analysis.PDE.planarSlitDomain`: the planar slit domain
  `S = {x ∈ ℝ² | 0 < x₀ ∨ x₁ ≠ 0}`.
* `PaperLib.Analysis.PDE.mixedCollisionHarmonicMode`: the planar Zaremba mode
  `u_{1/2}(x) = √((‖x‖ + x₀) / 2)`.
* `PaperLib.Analysis.PDE.mixedCollisionHarmonicW1p`: the canonical `W1p volume upperHalfUnitDisk 2`
  realization of `u_{1/2}`.

## Main results

* `PaperLib.Analysis.PDE.mem_frontier_upperHalfUnitDisk_of_abs_lt_one_zero`,
  `PaperLib.Analysis.PDE.zero_mem_frontier_upperHalfUnitDisk`,
  `PaperLib.Analysis.PDE.zaremba_mixed_boundary_conditions_upperHalfUnitDisk`:
  flat-boundary characterization and colliding homogeneous Dirichlet/Neumann boundary conditions on
  `∂Ω_+`.
* `PaperLib.Analysis.PDE.contDiffOn_mixedCollisionHarmonicMode`,
  `PaperLib.Analysis.PDE.harmonicOnNhd_mixedCollisionHarmonicMode`,
  `PaperLib.Analysis.PDE.laplacian_mixedCollisionHarmonicMode_eq_zero`,
  `PaperLib.Analysis.PDE.norm_gradient_mixedCollisionHarmonicMode_sq`,
  `PaperLib.Analysis.PDE.norm_iteratedFDeriv_two_mixedCollisionHarmonicMode_sq`:
  smoothness, harmonicity, and exact pointwise gradient and Hessian norms.
* `PaperLib.Analysis.PDE.integrableOn_rpow_upperHalfUnitDisk_iff`:
  sharp polar-integrability criterion `IntegrableOn (fun x ↦ ‖x‖ ^ s) Ω_+ ↔ -2 < s`.
* `PaperLib.Analysis.PDE.not_exists_w2p_lift_mixedCollisionHarmonicW1p`,
  `PaperLib.Analysis.PDE.exists_harmonic_w1p_not_w2p_upperHalfUnitDisk`:
  the Zaremba corner `W^{2,2}`-regularity breakdown theorem under standard Lean axioms.

## References

* P. Grisvard, *Elliptic Problems in Nonsmooth Domains*, SIAM, 2011.
  DOI: 10.1137/1.9781611972030.
* S. Nazarov and B. A. Plamenevsky, *Elliptic Problems in Domains with Piecewise Smooth
  Boundaries*, De Gruyter, 1994. DOI: 10.1515/9783110848915.
* E. Shamir, *Regularization of mixed second-order elliptic problems*, Israel J. Math. 6(2),
  150–168, 1968. DOI: 10.1007/bf02760180.
* R. M. Brown, *The mixed problem for Laplace's equation in a class of Lipschitz domains*,
  Comm. Partial Differential Equations 19(7–8), 1217–1233, 1994.
  DOI: 10.1080/03605309408821052.
* G. Savaré, *Regularity and perturbation results for mixed second order elliptic problems*,
  Comm. Partial Differential Equations 22(5–6), 869–899, 1997.
  DOI: 10.1080/03605309708821287.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Real Topology

/-! ### The upper half unit disk and planar slit domain -/

/-- The open upper half unit disk `Ω_+ = {x ∈ ℝ² | ‖x‖ < 1 ∧ 0 < x 1}` in
`EuclideanSpace ℝ (Fin 2)`. -/
def upperHalfUnitDisk : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{x : EuclideanSpace ℝ (Fin 2) | ‖x‖ < 1 ∧ 0 < x 1},
    (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt continuous_const
        ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous))⟩

/-- Membership characterization for `upperHalfUnitDisk`. -/
theorem mem_upperHalfUnitDisk {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ upperHalfUnitDisk ↔ ‖x‖ < 1 ∧ 0 < x 1 := by
  rfl

/-- Coercion of `upperHalfUnitDisk` to its underlying carrier set in `ℝ²`. -/
theorem upperHalfUnitDisk_coe :
    (upperHalfUnitDisk : Set (EuclideanSpace ℝ (Fin 2))) =
      {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ < 1 ∧ 0 < x 1} := by
  rfl

/-- The upper half unit disk lies inside the open unit ball around the origin. -/
theorem upperHalfUnitDisk_subset_ball :
    (upperHalfUnitDisk : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 1 := fun x hx ↦ by
  simpa [Metric.mem_ball, dist_zero_right] using (mem_upperHalfUnitDisk.mp hx).1

/-- The upper half unit disk is a bounded subset of `EuclideanSpace ℝ (Fin 2)`. -/
theorem isBounded_upperHalfUnitDisk :
    Bornology.IsBounded (upperHalfUnitDisk : Set (EuclideanSpace ℝ (Fin 2))) :=
  Metric.isBounded_ball.subset upperHalfUnitDisk_subset_ball

/-- The upper half unit disk is nonempty, witnessed by `(0, 1/2)`. -/
theorem upperHalfUnitDisk_nonempty :
    (upperHalfUnitDisk : Set (EuclideanSpace ℝ (Fin 2))).Nonempty := by
  refine ⟨(1 / 2 : ℝ) • Complex.orthonormalBasisOneI.repr Complex.I, ?_⟩
  rw [SetLike.mem_coe, mem_upperHalfUnitDisk, norm_smul, Complex.orthonormalBasisOneI.repr.norm_map]
  simp only [Real.norm_eq_abs, abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num), Complex.norm_I,
    mul_one, PiLp.smul_apply, Complex.orthonormalBasisOneI_repr_apply, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Complex.I_im, smul_eq_mul]
  constructor <;> norm_num

/-- The upper half unit disk is convex. -/
theorem convex_upperHalfUnitDisk :
    Convex ℝ (upperHalfUnitDisk : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro x hx y hy a b ha hb hab
  rw [SetLike.mem_coe, mem_upperHalfUnitDisk] at hx hy ⊢
  have hball : a • x + b • y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1
      (mem_ball_zero_iff.mpr hx.1) (mem_ball_zero_iff.mpr hy.1) ha hb hab
  refine ⟨mem_ball_zero_iff.mp hball, ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [zero_mul, zero_add, show b = 1 by linarith, one_mul]
    exact hy.2
  · nlinarith [hx.2, hy.2]

/-- The upper half unit disk is connected. -/
theorem isConnected_upperHalfUnitDisk :
    IsConnected (upperHalfUnitDisk : Set (EuclideanSpace ℝ (Fin 2))) :=
  convex_upperHalfUnitDisk.isConnected upperHalfUnitDisk_nonempty

/-- Every point of `upperHalfUnitDisk` has strictly positive Euclidean norm. -/
theorem norm_pos_of_mem_upperHalfUnitDisk {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ upperHalfUnitDisk) : 0 < ‖x‖ :=
  norm_pos_iff.mpr fun h0 ↦ by
    have h := (mem_upperHalfUnitDisk.mp hx).2
    rw [h0] at h
    simp at h

/-- The upper half unit disk has finite planar Lebesgue measure. -/
theorem volume_upperHalfUnitDisk_lt_top :
    volume (upperHalfUnitDisk : Set (EuclideanSpace ℝ (Fin 2))) < ⊤ :=
  isBounded_upperHalfUnitDisk.measure_lt_top

/-- Every point on the open flat diameter `{(x₀, 0) | |x₀| < 1}` lies on the topological boundary
`frontier upperHalfUnitDisk`. -/
theorem mem_frontier_upperHalfUnitDisk_of_abs_lt_one_zero {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : |x 0| < 1) (hx1 : x 1 = 0) :
    x ∈ frontier (upperHalfUnitDisk : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [frontier, upperHalfUnitDisk.isOpen.interior_eq]
  refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, fun hx ↦ by
    have h := (mem_upperHalfUnitDisk.mp hx).2
    linarith⟩
  set δ : ℝ := min (ε / 2) ((1 - |x 0|) / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ_lt_rem : δ < 1 - |x 0| := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have he1_norm : ‖e1‖ = 1 := by
    simp [e1]
  have hx_norm : ‖x‖ = |x 0| := by
    have hsq : ‖x‖ ^ 2 = |x 0| ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, hx1, sq_abs]
      simp [sq]
    nlinarith [norm_nonneg x, abs_nonneg (x 0)]
  refine ⟨x + δ • e1, ?_, ?_⟩
  · rw [SetLike.mem_coe, mem_upperHalfUnitDisk]
    refine ⟨?_, ?_⟩
    · calc
        ‖x + δ • e1‖ ≤ ‖x‖ + ‖δ • e1‖ := norm_add_le x (δ • e1)
        _ = |x 0| + δ := by
          rw [hx_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos, he1_norm, mul_one]
        _ < 1 := by linarith
    · simp [e1, hx1, hδ_pos]
  · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos hδ_pos, he1_norm, mul_one]
    exact hδ_lt_ε

/-- The Zaremba Dirichlet--Neumann collision point `0` lies on `frontier upperHalfUnitDisk`. -/
theorem zero_mem_frontier_upperHalfUnitDisk :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈
      frontier (upperHalfUnitDisk : Set (EuclideanSpace ℝ (Fin 2))) :=
  mem_frontier_upperHalfUnitDisk_of_abs_lt_one_zero (by simp) (by simp)

/-- The open planar slit domain `S = {x ∈ ℝ² | 0 < x₀ ∨ x₁ ≠ 0}`, corresponding to
`Complex.slitPlane = ℂ \ (-∞, 0]`. -/
def planarSlitDomain : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∨ x 1 ≠ 0},
    (isOpen_lt continuous_const
      ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous)).union
      (isOpen_ne_fun
        ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous)
        continuous_const)⟩

/-- Membership characterization for `planarSlitDomain`. -/
theorem mem_planarSlitDomain {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ planarSlitDomain ↔ 0 < x 0 ∨ x 1 ≠ 0 := by
  rfl

/-- The upper half unit disk is contained in `planarSlitDomain`. -/
theorem upperHalfUnitDisk_subset_planarSlitDomain :
    (upperHalfUnitDisk : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      (planarSlitDomain : Set (EuclideanSpace ℝ (Fin 2))) := fun _ hx ↦
  Or.inr (ne_of_gt (mem_upperHalfUnitDisk.mp hx).2)

/-! ### The planar Zaremba harmonic mode -/

/-- The planar Zaremba singular harmonic mode `u_{1/2}(x) = √((‖x‖ + x₀) / 2)` on
`EuclideanSpace ℝ (Fin 2)`. -/
def mixedCollisionHarmonicMode (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt ((‖x‖ + x 0) / 2)

/-- Definitional unfolding of `mixedCollisionHarmonicMode`. -/
theorem mixedCollisionHarmonicMode_def (x : EuclideanSpace ℝ (Fin 2)) :
    mixedCollisionHarmonicMode x = Real.sqrt ((‖x‖ + x 0) / 2) := by
  rfl

/-- `mixedCollisionHarmonicMode` is nonnegative everywhere on `ℝ²`. -/
theorem mixedCollisionHarmonicMode_nonneg (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ mixedCollisionHarmonicMode x :=
  Real.sqrt_nonneg _

/-- `mixedCollisionHarmonicMode` vanishes at the origin. -/
@[simp]
theorem mixedCollisionHarmonicMode_zero : mixedCollisionHarmonicMode 0 = 0 := by
  simp [mixedCollisionHarmonicMode_def]

/-- `mixedCollisionHarmonicMode` is globally continuous on `ℝ²`. -/
@[fun_prop]
theorem continuous_mixedCollisionHarmonicMode : Continuous mixedCollisionHarmonicMode := by
  unfold mixedCollisionHarmonicMode
  exact Real.continuous_sqrt.comp
    ((continuous_norm.add (EuclideanSpace.proj 0).continuous).div_const 2)

/-- Everywhere on `ℝ²`, the square of `mixedCollisionHarmonicMode x` equals `(‖x‖ + x₀) / 2`. -/
theorem mixedCollisionHarmonicMode_sq (x : EuclideanSpace ℝ (Fin 2)) :
    (mixedCollisionHarmonicMode x) ^ 2 = (‖x‖ + x 0) / 2 := by
  rw [mixedCollisionHarmonicMode_def, Real.sq_sqrt]
  have hx0 : |x 0| ≤ ‖x‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (0 : Fin 2)
  linarith [neg_abs_le (x 0)]

/-- `mixedCollisionHarmonicMode` is strictly positive on `planarSlitDomain`. -/
theorem mixedCollisionHarmonicMode_pos_of_mem_slit {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ planarSlitDomain) : 0 < mixedCollisionHarmonicMode x := by
  rw [mixedCollisionHarmonicMode_def, Real.sqrt_pos]
  rcases mem_planarSlitDomain.mp hx with hx0 | hx1
  · linarith [norm_nonneg x]
  · have hsq : (x 0) ^ 2 < ‖x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      have hx1_pos : 0 < (x 1) ^ 2 := sq_pos_of_ne_zero hx1
      simp only [Real.norm_eq_abs, sq_abs]
      linarith
    have hlt : |x 0| < ‖x‖ := by
      nlinarith [norm_nonneg x, abs_nonneg (x 0), sq_abs (x 0)]
    linarith [neg_abs_le (x 0)]

/-- `mixedCollisionHarmonicMode` is strictly positive on `upperHalfUnitDisk`. -/
theorem mixedCollisionHarmonicMode_pos_of_mem {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ upperHalfUnitDisk) : 0 < mixedCollisionHarmonicMode x :=
  mixedCollisionHarmonicMode_pos_of_mem_slit (upperHalfUnitDisk_subset_planarSlitDomain hx)

/-- On `upperHalfUnitDisk`, the Zaremba harmonic mode is bounded above by `1`. -/
theorem mixedCollisionHarmonicMode_le_one_on_upperHalfUnitDisk {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ upperHalfUnitDisk) : mixedCollisionHarmonicMode x ≤ 1 := by
  rw [mixedCollisionHarmonicMode_def]
  have hx0 : x 0 ≤ ‖x‖ := (le_abs_self (x 0)).trans (by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (0 : Fin 2))
  have hle : (‖x‖ + x 0) / 2 ≤ 1 := by linarith [(mem_upperHalfUnitDisk.mp hx).1]
  exact (Real.sqrt_le_sqrt hle).trans_eq Real.sqrt_one

/-- `mixedCollisionHarmonicMode` vanishes along the closed negative horizontal ray
`{x ∈ ℝ² | x₀ ≤ 0 ∧ x₁ = 0}` (the Dirichlet half-axis on the flat boundary of `upperHalfUnitDisk`).
-/
theorem mixedCollisionHarmonicMode_eq_zero_of_nonpos_zero {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : x 0 ≤ 0) (hx1 : x 1 = 0) : mixedCollisionHarmonicMode x = 0 := by
  have hnorm : ‖x‖ = -x 0 := by
    have hsq : ‖x‖ ^ 2 = (-x 0) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, hx1]
      simp [sq]
    nlinarith [norm_nonneg x, hx0]
  rw [mixedCollisionHarmonicMode_def, hnorm, neg_add_cancel, zero_div, Real.sqrt_zero]

/-- On the positive horizontal ray `{x ∈ ℝ² | 0 < x₀ ∧ x₁ = 0}`, `mixedCollisionHarmonicMode`
equals `√(x₀)`. -/
theorem mixedCollisionHarmonicMode_of_pos_zero {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : 0 < x 0) (hx1 : x 1 = 0) : mixedCollisionHarmonicMode x = Real.sqrt (x 0) := by
  have hnorm : ‖x‖ = x 0 := by
    have hsq : ‖x‖ ^ 2 = (x 0) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, hx1]
      simp [sq]
    nlinarith [norm_nonneg x, hx0]
  rw [mixedCollisionHarmonicMode_def, hnorm]
  ring_nf

/-! ### Complex square-root representation on the planar slit domain -/

private abbrev r2ToComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

private lemma r2ToComplex_re (x : EuclideanSpace ℝ (Fin 2)) : (r2ToComplex x).re = x 0 := by
  simp [r2ToComplex, Complex.orthonormalBasisOneI_repr_symm_apply]

private lemma r2ToComplex_im (x : EuclideanSpace ℝ (Fin 2)) : (r2ToComplex x).im = x 1 := by
  simp [r2ToComplex, Complex.orthonormalBasisOneI_repr_symm_apply]

private lemma r2ToComplex_mem_slitPlane {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ planarSlitDomain) : r2ToComplex x ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff, r2ToComplex_re, r2ToComplex_im]
  exact mem_planarSlitDomain.mp hx

private def complexSqrtMode (z : ℂ) : ℝ :=
  (z ^ ((1 / 2 : ℝ) : ℂ)).re

/-- On `planarSlitDomain`, `mixedCollisionHarmonicMode x` agrees with the real part of the
principal complex square root `(x₀ + i x₁)^{1/2}`. -/
theorem mixedCollisionHarmonicMode_eq_re_cpow_of_mem_slit {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ planarSlitDomain) :
    mixedCollisionHarmonicMode x =
      ((Complex.orthonormalBasisOneI.repr.symm x) ^ ((1 / 2 : ℝ) : ℂ)).re := by
  set z : ℂ := r2ToComplex x
  set w : ℂ := z ^ ((1 / 2 : ℝ) : ℂ)
  have hz_ne : z ≠ 0 := Complex.slitPlane_ne_zero (r2ToComplex_mem_slitPlane hx)
  have hw_sq : w ^ 2 = z := by
    rw [sq, ← Complex.cpow_add _ _ hz_ne]
    norm_num
  have hre_sq : w.re ^ 2 - w.im ^ 2 = x 0 := by
    have h1 : (w ^ 2).re = z.re := congrArg Complex.re hw_sq
    rw [sq, Complex.mul_re, ← sq, ← sq, r2ToComplex_re] at h1
    exact h1
  have hnorm_sq : w.re ^ 2 + w.im ^ 2 = ‖x‖ := by
    have h1 : ‖w‖ ^ 2 = ‖z‖ := by
      rw [← norm_pow, hw_sq]
    rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, r2ToComplex.norm_map] at h1
    exact h1
  have hre_nonneg : 0 ≤ w.re := by
    dsimp only [w]
    rw [Complex.cpow_def_of_ne_zero hz_ne, Complex.exp_re]
    have him : (Complex.log z * ((1 / 2 : ℝ) : ℂ)).im = Complex.arg z / 2 := by
      rw [Complex.mul_im, Complex.log_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
      ring
    rw [him]
    have hcos : 0 ≤ Real.cos (Complex.arg z / 2) :=
      Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith [Complex.arg_le_pi z]⟩
    exact mul_nonneg (Real.exp_nonneg _) hcos
  have hval : (‖x‖ + x 0) / 2 = w.re ^ 2 := by linarith
  rw [mixedCollisionHarmonicMode_def, hval, Real.sqrt_sq hre_nonneg]

/-- On `upperHalfUnitDisk`, `mixedCollisionHarmonicMode x` agrees with the real part of the
principal complex square root `(x₀ + i x₁)^{1/2}`. -/
theorem mixedCollisionHarmonicMode_eq_re_cpow_of_mem {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ upperHalfUnitDisk) :
    mixedCollisionHarmonicMode x =
      ((Complex.orthonormalBasisOneI.repr.symm x) ^ ((1 / 2 : ℝ) : ℂ)).re :=
  mixedCollisionHarmonicMode_eq_re_cpow_of_mem_slit (upperHalfUnitDisk_subset_planarSlitDomain hx)

private lemma mixedCollisionHarmonicMode_eventuallyEq_complexSqrtMode
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ planarSlitDomain) :
    mixedCollisionHarmonicMode =ᶠ[𝓝 x] complexSqrtMode ∘ r2ToComplex :=
  Filter.eventuallyEq_of_mem (planarSlitDomain.isOpen.mem_nhds hx) fun _ hy ↦
    mixedCollisionHarmonicMode_eq_re_cpow_of_mem_slit hy

/-! ### Smoothness, harmonicity, mixed boundary conditions, explicit gradient, and Hessian -/

private lemma contDiffAt_cpow_const_of_slitPlane {z : ℂ} (hz : z ∈ Complex.slitPlane)
    (w : ℂ) {n : WithTop ℕ∞} : ContDiffAt ℂ n (fun ζ : ℂ ↦ ζ ^ w) z := by
  have hmem : Complex.slitPlane ∈ 𝓝 z := Complex.isOpen_slitPlane.mem_nhds hz
  have heq : (fun ζ : ℂ ↦ ζ ^ w) =ᶠ[𝓝 z] fun ζ : ℂ ↦ Complex.exp (Complex.log ζ * w) :=
    Filter.eventuallyEq_of_mem hmem fun ζ hζ ↦
      Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hζ) w
  exact (Complex.contDiff_exp.contDiffAt.comp z
    ((Complex.contDiffAt_log hz).mul contDiffAt_const)).congr_of_eventuallyEq heq

/-- `mixedCollisionHarmonicMode` is infinitely differentiable on `planarSlitDomain`. -/
theorem contDiffOn_mixedCollisionHarmonicMode_slit :
    ContDiffOn ℝ ⊤ mixedCollisionHarmonicMode
      (planarSlitDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro x hx
  have hcpow : ContDiffAt ℝ ⊤ (fun ζ : ℂ ↦ ζ ^ ((1 / 2 : ℝ) : ℂ)) (r2ToComplex x) :=
    (contDiffAt_cpow_const_of_slitPlane (r2ToComplex_mem_slitPlane hx)
      ((1 / 2 : ℝ) : ℂ)).restrict_scalars ℝ
  have hcomp : ContDiffAt ℝ ⊤ (complexSqrtMode ∘ r2ToComplex) x :=
    Complex.reCLM.contDiff.contDiffAt.comp x
      (hcpow.comp x r2ToComplex.toContinuousLinearMap.contDiff.contDiffAt)
  exact (hcomp.congr_of_eventuallyEq
    (mixedCollisionHarmonicMode_eventuallyEq_complexSqrtMode hx)).contDiffWithinAt

/-- `mixedCollisionHarmonicMode` is infinitely differentiable on `upperHalfUnitDisk`. -/
theorem contDiffOn_mixedCollisionHarmonicMode :
    ContDiffOn ℝ ⊤ mixedCollisionHarmonicMode
      (upperHalfUnitDisk : Set (EuclideanSpace ℝ (Fin 2))) :=
  contDiffOn_mixedCollisionHarmonicMode_slit.mono upperHalfUnitDisk_subset_planarSlitDomain

/-- `mixedCollisionHarmonicMode` is harmonic on a neighborhood of every point in
`planarSlitDomain`. -/
theorem harmonicOnNhd_mixedCollisionHarmonicMode_slit :
    HarmonicOnNhd mixedCollisionHarmonicMode
      (planarSlitDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro x hx
  have hcpow : HarmonicAt (fun ζ : ℂ ↦ ζ ^ ((1 / 2 : ℝ) : ℂ)) (r2ToComplex x) :=
    (contDiffAt_cpow_const_of_slitPlane (n := 2) (r2ToComplex_mem_slitPlane hx)
      ((1 / 2 : ℝ) : ℂ)).harmonicAt
  have hre : HarmonicAt complexSqrtMode (r2ToComplex x) := hcpow.comp_CLM Complex.reCLM
  have hpull : HarmonicAt (complexSqrtMode ∘ r2ToComplex) x :=
    (harmonicAt_comp_linearIsometryEquiv_right_iff r2ToComplex).mpr hre
  exact (harmonicAt_congr_nhds
    (mixedCollisionHarmonicMode_eventuallyEq_complexSqrtMode hx)).mpr hpull

/-- `mixedCollisionHarmonicMode` is harmonic on a neighborhood of every point in
`upperHalfUnitDisk`. -/
theorem harmonicOnNhd_mixedCollisionHarmonicMode :
    HarmonicOnNhd mixedCollisionHarmonicMode
      (upperHalfUnitDisk : Set (EuclideanSpace ℝ (Fin 2))) :=
  fun _ hx ↦ harmonicOnNhd_mixedCollisionHarmonicMode_slit _
    (upperHalfUnitDisk_subset_planarSlitDomain hx)

/-- Pointwise harmonicity `Δ u_{1/2}(x) = 0` of `mixedCollisionHarmonicMode` at every point of
`upperHalfUnitDisk`. -/
theorem laplacian_mixedCollisionHarmonicMode_eq_zero {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ upperHalfUnitDisk) :
    Δ mixedCollisionHarmonicMode x = 0 :=
  (harmonicOnNhd_mixedCollisionHarmonicMode x hx).2.eq_of_nhds

private lemma gradient_re_of_hasDerivAt {g : ℂ → ℂ} {g' z : ℂ} (hg : HasDerivAt g g' z) :
    gradient (fun ζ : ℂ ↦ (g ζ).re) z = star g' := by
  have hfderiv : HasFDerivAt (fun ζ : ℂ ↦ (g ζ).re)
      (Complex.reCLM.comp (((ContinuousLinearMap.id ℂ ℂ).smulRight g').restrictScalars ℝ)) z :=
    Complex.reCLM.hasFDerivAt.comp z (hg.hasFDerivAt.restrictScalars ℝ)
  have hgrad : HasGradientAt (fun ζ : ℂ ↦ (g ζ).re) (star g') z := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hfderiv.congr_fderiv ?_
    ext h
    simp [InnerProductSpace.toDual_apply_apply, Complex.inner, ContinuousLinearMap.smulRight_apply]
  exact hgrad.gradient

private lemma hasDerivAt_cpow_half {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (fun ζ : ℂ ↦ ζ ^ ((1 / 2 : ℝ) : ℂ))
      (((1 / 2 : ℝ) : ℂ) * z ^ ((-1 / 2 : ℝ) : ℂ)) z := by
  have h := (hasDerivAt_id z).cpow_const hz (c := ((1 / 2 : ℝ) : ℂ))
  have hexp : ((1 / 2 : ℝ) : ℂ) - 1 = ((-1 / 2 : ℝ) : ℂ) := by push_cast; ring
  rwa [hexp, mul_one] at h

/-- Explicit complex-conjugate formula for the gradient of `mixedCollisionHarmonicMode` on
`planarSlitDomain`. -/
theorem gradient_mixedCollisionHarmonicMode_eq_of_mem_slit {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ planarSlitDomain) :
    gradient mixedCollisionHarmonicMode x =
      Complex.orthonormalBasisOneI.repr
        (star (((1 / 2 : ℝ) : ℂ) *
          (Complex.orthonormalBasisOneI.repr.symm x) ^ ((-1 / 2 : ℝ) : ℂ))) := by
  have hgrad_eq :
      gradient mixedCollisionHarmonicMode x = gradient (complexSqrtMode ∘ r2ToComplex) x := by
    simp only [gradient,
      (mixedCollisionHarmonicMode_eventuallyEq_complexSqrtMode hx).fderiv_eq]
  rw [hgrad_eq, gradient_comp_linearIsometryEquiv_right r2ToComplex complexSqrtMode x]
  exact congrArg r2ToComplex.symm
    (gradient_re_of_hasDerivAt (hasDerivAt_cpow_half (r2ToComplex_mem_slitPlane hx)))

/-- Explicit complex-conjugate formula for the gradient of `mixedCollisionHarmonicMode` on
`upperHalfUnitDisk`. -/
theorem gradient_mixedCollisionHarmonicMode_eq {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ upperHalfUnitDisk) :
    gradient mixedCollisionHarmonicMode x =
      Complex.orthonormalBasisOneI.repr
        (star (((1 / 2 : ℝ) : ℂ) *
          (Complex.orthonormalBasisOneI.repr.symm x) ^ ((-1 / 2 : ℝ) : ℂ))) :=
  gradient_mixedCollisionHarmonicMode_eq_of_mem_slit (upperHalfUnitDisk_subset_planarSlitDomain hx)

/-- Along the open positive horizontal ray `{x ∈ ℝ² | 0 < x₀ ∧ x₁ = 0}` (which contains the
Neumann boundary arc of `upperHalfUnitDisk`), the vertical directional derivative of
`mixedCollisionHarmonicMode` vanishes. -/
theorem inner_gradient_mixedCollisionHarmonicMode_single_one_eq_zero
    {x : EuclideanSpace ℝ (Fin 2)} (hx0 : 0 < x 0) (hx1 : x 1 = 0) :
    ⟪gradient mixedCollisionHarmonicMode x, EuclideanSpace.single 1 (1 : ℝ)⟫_ℝ = 0 := by
  have hx_slit : x ∈ planarSlitDomain := Or.inl hx0
  rw [gradient_mixedCollisionHarmonicMode_eq_of_mem_slit hx_slit]
  have hz : Complex.orthonormalBasisOneI.repr.symm x = ((x 0 : ℝ) : ℂ) := by
    rw [Complex.orthonormalBasisOneI_repr_symm_apply, hx1]
    simp
  rw [hz, ← Complex.ofReal_cpow hx0.le (-1 / 2 : ℝ)]
  have hstar : star (((1 / 2 : ℝ) : ℂ) * (((x 0) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)) =
      (((1 / 2 : ℝ) * (x 0) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Complex.star_def, Complex.conj_ofReal]
  rw [hstar, EuclideanSpace.inner_single_right, one_mul, Complex.orthonormalBasisOneI_repr_apply]
  simp

/-- **Planar Zaremba mixed boundary collision on `∂Ω_+`**: on the flat boundary of
`upperHalfUnitDisk`, the junction point `0` lies in `frontier upperHalfUnitDisk`, the mode
`mixedCollisionHarmonicMode` vanishes on the left boundary arc `{-1 < x₀ ≤ 0, x₁ = 0} ⊆ ∂Ω_+`
(homogeneous Dirichlet condition), and it is smooth across the right boundary arc
`{0 < x₀ < 1, x₁ = 0} ⊆ ∂Ω_+` with vanishing outward normal derivative
`⟪∇ u_{1/2}(x), -e₁⟫ = 0` (homogeneous Neumann condition). -/
theorem zaremba_mixed_boundary_conditions_upperHalfUnitDisk :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈
      frontier (upperHalfUnitDisk : Set (EuclideanSpace ℝ (Fin 2))) ∧
    (∀ x : EuclideanSpace ℝ (Fin 2), -1 < x 0 → x 0 ≤ 0 → x 1 = 0 →
      x ∈ frontier (upperHalfUnitDisk : Set (EuclideanSpace ℝ (Fin 2))) ∧
      mixedCollisionHarmonicMode x = 0) ∧
    (∀ x : EuclideanSpace ℝ (Fin 2), 0 < x 0 → x 0 < 1 → x 1 = 0 →
      x ∈ frontier (upperHalfUnitDisk : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ContDiffAt ℝ ⊤ mixedCollisionHarmonicMode x ∧
      ⟪gradient mixedCollisionHarmonicMode x, -EuclideanSpace.single 1 (1 : ℝ)⟫_ℝ = 0) := by
  refine ⟨zero_mem_frontier_upperHalfUnitDisk, ?_, ?_⟩
  · intro x hlo hhi hx1
    exact ⟨mem_frontier_upperHalfUnitDisk_of_abs_lt_one_zero
      (abs_lt.mpr ⟨hlo, by linarith⟩) hx1,
      mixedCollisionHarmonicMode_eq_zero_of_nonpos_zero hhi hx1⟩
  · intro x hlo hhi hx1
    refine ⟨mem_frontier_upperHalfUnitDisk_of_abs_lt_one_zero
      (abs_lt.mpr ⟨by linarith, hhi⟩) hx1,
      contDiffOn_mixedCollisionHarmonicMode_slit.contDiffAt
        (planarSlitDomain.isOpen.mem_nhds (Or.inl hlo)), ?_⟩
    rw [inner_neg_right, inner_gradient_mixedCollisionHarmonicMode_single_one_eq_zero hlo hx1,
      neg_zero]

/-- Pointwise gradient norm identity `‖∇ u_{1/2}(x)‖ = (1 / 2) ‖x‖^{-1/2}` on
`upperHalfUnitDisk`. -/
theorem norm_gradient_mixedCollisionHarmonicMode {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ upperHalfUnitDisk) :
    ‖gradient mixedCollisionHarmonicMode x‖ = (1 / 2 : ℝ) * ‖x‖ ^ (-1 / 2 : ℝ) := by
  rw [gradient_mixedCollisionHarmonicMode_eq hx, Complex.orthonormalBasisOneI.repr.norm_map,
    norm_star, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num),
    Complex.norm_cpow_real, r2ToComplex.norm_map]

/-- Pointwise squared gradient norm identity `‖∇ u_{1/2}(x)‖² = (1 / 4) ‖x‖⁻¹` on
`upperHalfUnitDisk`. -/
theorem norm_gradient_mixedCollisionHarmonicMode_sq {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ upperHalfUnitDisk) :
    ‖gradient mixedCollisionHarmonicMode x‖ ^ 2 = (1 / 4 : ℝ) * ‖x‖⁻¹ := by
  rw [norm_gradient_mixedCollisionHarmonicMode hx, mul_pow,
    ← Real.rpow_natCast (‖x‖ ^ (-1 / 2 : ℝ)) 2,
    ← Real.rpow_mul (norm_nonneg x)]
  norm_num [Real.rpow_neg_one]

private lemma hasDerivAt_half_cpow_neg_half {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (fun ζ : ℂ ↦ ((1 / 2 : ℝ) : ℂ) * ζ ^ ((-1 / 2 : ℝ) : ℂ))
      (((-1 / 4 : ℝ) : ℂ) * z ^ ((-3 / 2 : ℝ) : ℂ)) z := by
  have h := ((hasDerivAt_id z).cpow_const hz (c := ((-1 / 2 : ℝ) : ℂ))).const_mul ((1 / 2 : ℝ) : ℂ)
  have hexp : ((-1 / 2 : ℝ) : ℂ) - 1 = ((-3 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hexp, mul_one] at h
  exact h.congr_deriv (by dsimp only [id]; push_cast; ring)

private lemma fderiv_gradient_mixedCollisionHarmonicMode_apply
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ planarSlitDomain)
    (v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (gradient mixedCollisionHarmonicMode) x v =
      r2ToComplex.symm (Complex.conjLIE
        ((((-1 / 4 : ℝ) : ℂ) * (r2ToComplex x) ^ ((-3 / 2 : ℝ) : ℂ)) * r2ToComplex v)) := by
  let h : ℂ → ℂ := fun ζ ↦ ((1 / 2 : ℝ) : ℂ) * ζ ^ ((-1 / 2 : ℝ) : ℂ)
  have heq : gradient mixedCollisionHarmonicMode =ᶠ[𝓝 x]
      fun y ↦ r2ToComplex.symm (Complex.conjLIE (h (r2ToComplex y))) :=
    Filter.eventuallyEq_of_mem (planarSlitDomain.isOpen.mem_nhds hx) fun y hy ↦ by
      rw [gradient_mixedCollisionHarmonicMode_eq_of_mem_slit hy, Complex.conjLIE_apply]
      rfl
  have hd_h : HasFDerivAt h
      (((ContinuousLinearMap.id ℂ ℂ).smulRight
        (((-1 / 4 : ℝ) : ℂ) * (r2ToComplex x) ^ ((-3 / 2 : ℝ) : ℂ))).restrictScalars ℝ)
      (r2ToComplex x) :=
    (hasDerivAt_half_cpow_neg_half (r2ToComplex_mem_slitPlane hx)).hasFDerivAt.restrictScalars ℝ
  have hd_comp : HasFDerivAt (fun y ↦ r2ToComplex.symm (Complex.conjLIE (h (r2ToComplex y))))
      ((r2ToComplex.symm.toContinuousLinearMap.comp Complex.conjLIE.toContinuousLinearMap).comp
        ((((ContinuousLinearMap.id ℂ ℂ).smulRight
          (((-1 / 4 : ℝ) : ℂ) * (r2ToComplex x) ^ ((-3 / 2 : ℝ) : ℂ))).restrictScalars ℝ).comp
          r2ToComplex.toContinuousLinearMap)) x :=
    (r2ToComplex.symm.toContinuousLinearMap.comp
      Complex.conjLIE.toContinuousLinearMap).hasFDerivAt.comp x
      (hd_h.comp x r2ToComplex.toContinuousLinearMap.hasFDerivAt)
  rw [heq.fderiv_eq, hd_comp.fderiv]
  simp [ContinuousLinearMap.smulRight_apply, mul_comm]

/-- Pointwise operator-norm identity for the second derivative (Hessian) of
`mixedCollisionHarmonicMode` on `upperHalfUnitDisk`:
`‖D² u_{1/2}(x)‖ = (1 / 4) ‖x‖^{-3/2}`. -/
theorem norm_iteratedFDeriv_two_mixedCollisionHarmonicMode {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ upperHalfUnitDisk) :
    ‖iteratedFDeriv ℝ 2 mixedCollisionHarmonicMode x‖ = (1 / 4 : ℝ) * ‖x‖ ^ (-3 / 2 : ℝ) := by
  have hx_slit : x ∈ planarSlitDomain := upperHalfUnitDisk_subset_planarSlitDomain hx
  rw [← norm_iteratedGradientChain mixedCollisionHarmonicMode 1 x,
    iteratedGradientChain_succ, iteratedGradientChain_zero]
  set c : ℝ := (1 / 4 : ℝ) * ‖x‖ ^ (-3 / 2 : ℝ)
  have hc_nonneg : 0 ≤ c := by
    dsimp only [c]
    positivity
  have hnorm_coeff :
      ‖(((-1 / 4 : ℝ) : ℂ) * (r2ToComplex x) ^ ((-3 / 2 : ℝ) : ℂ))‖ = c := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (show (-1 / 4 : ℝ) < 0 by norm_num),
      Complex.norm_cpow_real, r2ToComplex.norm_map]
    norm_num [c]
  have hnorm_apply : ∀ v : EuclideanSpace ℝ (Fin 2),
      ‖fderiv ℝ (gradient mixedCollisionHarmonicMode) x v‖ = c * ‖v‖ := fun v ↦ by
    rw [fderiv_gradient_mixedCollisionHarmonicMode_apply hx_slit v, r2ToComplex.symm.norm_map,
      Complex.conjLIE.norm_map, norm_mul, hnorm_coeff, r2ToComplex.norm_map]
  refine le_antisymm ?_ ?_
  · exact ContinuousLinearMap.opNorm_le_bound _ hc_nonneg fun v ↦ (hnorm_apply v).le
  · have he0_norm : ‖r2ToComplex.symm (1 : ℂ)‖ = 1 := by
      rw [r2ToComplex.symm.norm_map, norm_one]
    have hle := ContinuousLinearMap.le_opNorm
      (fderiv ℝ (gradient mixedCollisionHarmonicMode) x) (r2ToComplex.symm (1 : ℂ))
    simp only [hnorm_apply, he0_norm, mul_one] at hle
    exact hle

/-- Pointwise squared Hessian operator-norm identity
`‖D² u_{1/2}(x)‖² = (1 / 16) ‖x‖⁻³` on `upperHalfUnitDisk`. -/
theorem norm_iteratedFDeriv_two_mixedCollisionHarmonicMode_sq {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ upperHalfUnitDisk) :
    ‖iteratedFDeriv ℝ 2 mixedCollisionHarmonicMode x‖ ^ 2 = (1 / 16 : ℝ) * ‖x‖ ^ (-3 : ℝ) := by
  rw [norm_iteratedFDeriv_two_mixedCollisionHarmonicMode hx, mul_pow,
    ← Real.rpow_natCast (‖x‖ ^ (-3 / 2 : ℝ)) 2,
    ← Real.rpow_mul (norm_nonneg x)]
  norm_num

/-- Pointwise squared Hessian lower bound `(1 / 16) ‖x‖⁻³ ≤ ‖D² u_{1/2}(x)‖²` on
`upperHalfUnitDisk`. -/
theorem hessian_mixedCollisionHarmonicMode_norm_sq_ge {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ upperHalfUnitDisk) :
    (1 / 16 : ℝ) * ‖x‖ ^ (-3 : ℝ) ≤ ‖iteratedFDeriv ℝ 2 mixedCollisionHarmonicMode x‖ ^ 2 :=
  (norm_iteratedFDeriv_two_mixedCollisionHarmonicMode_sq hx).ge

/-! ### Sharp polar-coordinate integrability on the upper half unit disk -/

private lemma setLIntegral_rpow_upperHalfUnitDisk (s : ℝ) :
    ∫⁻ x in (upperHalfUnitDisk : Set (EuclideanSpace ℝ (Fin 2))), ENNReal.ofReal (‖x‖ ^ s) =
      (∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (s + 1))) *
        volume (Set.Ioo (0 : ℝ) π) := by
  let Sℂ : Set ℂ := {z : ℂ | ‖z‖ < 1 ∧ 0 < z.im}
  have hS_open : IsOpen Sℂ :=
    (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  let gℂ : ℂ → ℝ≥0∞ := Sℂ.indicator fun z ↦ ENNReal.ofReal (‖z‖ ^ s)
  have hg_meas : Measurable gℂ :=
    ((continuous_norm.measurable.pow_const s).ennreal_ofReal).indicator hS_open.measurableSet
  have hcomp : (upperHalfUnitDisk : Set (EuclideanSpace ℝ (Fin 2))).indicator
      (fun x ↦ ENNReal.ofReal (‖x‖ ^ s)) = fun x ↦ gℂ (r2ToComplex x) := by
    ext x
    by_cases hx : x ∈ (upperHalfUnitDisk : Set (EuclideanSpace ℝ (Fin 2)))
    · have hxm := mem_upperHalfUnitDisk.mp hx
      have hxS : r2ToComplex x ∈ Sℂ :=
        ⟨by rw [r2ToComplex.norm_map]; exact hxm.1, by rw [r2ToComplex_im]; exact hxm.2⟩
      dsimp only [gℂ]
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hxS, r2ToComplex.norm_map]
    · have hxS : r2ToComplex x ∉ Sℂ := fun h ↦ hx <| mem_upperHalfUnitDisk.mpr
        ⟨by rw [← r2ToComplex.norm_map]; exact h.1, by rw [← r2ToComplex_im]; exact h.2⟩
      dsimp only [gℂ]
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hxS]
  have heq_polar :
      (∫⁻ x in (upperHalfUnitDisk : Set (EuclideanSpace ℝ (Fin 2))), ENNReal.ofReal (‖x‖ ^ s)) =
        ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 • gℂ (Complex.polarCoord.symm p) := by
    rw [← lintegral_indicator upperHalfUnitDisk.isOpen.measurableSet, hcomp,
      Complex.orthonormalBasisOneI.measurePreserving_repr_symm.lintegral_comp hg_meas,
      ← Complex.lintegral_comp_polarCoord_symm]
  let W : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) π
  have hW_meas : MeasurableSet W := measurableSet_Ioo.prod measurableSet_Ioo
  have hW_sub : W ⊆ polarCoord.target := fun ⟨_, _⟩ ⟨hr, hθ⟩ ↦
    ⟨hr.1, by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  have hmem_iff : ∀ p ∈ polarCoord.target, Complex.polarCoord.symm p ∈ Sℂ ↔ p ∈ W := by
    rintro ⟨r, θ⟩ ⟨hr_pos, hθ_lo, hθ_hi⟩
    have him : (Complex.polarCoord.symm (r, θ)).im = r * Real.sin θ := by
      rw [Complex.polarCoord_symm_apply]
      dsimp only
      rw [Complex.im_ofReal_mul, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im,
        Complex.ofReal_re, zero_add]
    have hnorm : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hr_pos]
    constructor
    · rintro ⟨hn, hr_im⟩
      rw [hnorm] at hn
      rw [him] at hr_im
      have hsin_pos : 0 < Real.sin θ := pos_of_mul_pos_right hr_im hr_pos.le
      refine ⟨⟨hr_pos, hn⟩, ?_, hθ_hi⟩
      by_contra hle
      have hnonneg : 0 ≤ Real.sin (-θ) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      rw [Real.sin_neg] at hnonneg
      linarith
    · rintro ⟨⟨_, hr1⟩, hθ1, hθ2⟩
      refine ⟨by rwa [hnorm], ?_⟩
      rw [him]
      exact mul_pos hr_pos (Real.sin_pos_of_pos_of_lt_pi hθ1 hθ2)
  have hind : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • gℂ (Complex.polarCoord.symm p) =
        W.indicator (fun q : ℝ × ℝ ↦ ENNReal.ofReal (q.1 ^ (s + 1))) p := by
    rintro ⟨r, θ⟩ hp
    by_cases hpW : (r, θ) ∈ W
    · have hr_mul : r * r ^ s = r ^ (s + 1) := by
        simpa [Real.rpow_one, add_comm 1 s] using (Real.rpow_add hp.1 1 s).symm
      dsimp only [gℂ]
      rw [Set.indicator_of_mem ((hmem_iff _ hp).mpr hpW), Set.indicator_of_mem hpW,
        Complex.norm_polarCoord_symm, abs_of_pos hp.1, smul_eq_mul,
        ← ENNReal.ofReal_mul hp.1.le, hr_mul]
    · dsimp only [gℂ]
      rw [Set.indicator_of_notMem (fun h ↦ hpW ((hmem_iff _ hp).mp h)),
        Set.indicator_of_notMem hpW, smul_zero]
  have hvol_eq : (volume : Measure (ℝ × ℝ)).restrict W =
      (volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) π)) :=
    (Measure.prod_restrict _ _).symm
  rw [heq_polar, setLIntegral_congr_fun polarCoord.open_target.measurableSet hind,
    setLIntegral_indicator hW_meas, Set.inter_eq_self_of_subset_left hW_sub, hvol_eq,
    lintegral_prod _ (((measurable_fst.pow_const (s + 1)).ennreal_ofReal).aemeasurable)]
  simp only [lintegral_const, Measure.restrict_apply_univ]
  exact lintegral_mul_const _ ((measurable_id.pow_const (s + 1)).ennreal_ofReal)

/-- Sharp radial integrability criterion on `upperHalfUnitDisk`: `x ↦ ‖x‖ ^ s` is Lebesgue
integrable on `Ω_+` if and only if `-2 < s`. -/
theorem integrableOn_rpow_upperHalfUnitDisk_iff {s : ℝ} :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ s)
      (upperHalfUnitDisk : Set (EuclideanSpace ℝ (Fin 2))) ↔ -2 < s := by
  have hθ_ne_zero : volume (Set.Ioo (0 : ℝ) π) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith [Real.pi_pos]))
  have hθ_lt_top : volume (Set.Ioo (0 : ℝ) π) < ⊤ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  have hen_Ω :
      (∫⁻ x in (upperHalfUnitDisk : Set (EuclideanSpace ℝ (Fin 2))), ‖‖x‖ ^ s‖ₑ) =
        ∫⁻ x in (upperHalfUnitDisk : Set (EuclideanSpace ℝ (Fin 2))),
          ENNReal.ofReal (‖x‖ ^ s) :=
    setLIntegral_congr_fun upperHalfUnitDisk.isOpen.measurableSet fun x _ ↦
      Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg x) s)
  have hen_r : (∫⁻ r in Set.Ioo (0 : ℝ) 1, ‖r ^ (s + 1)‖ₑ) =
      ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (s + 1)) :=
    setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦
      Real.eNorm_eq_ofReal (Real.rpow_nonneg hr.1.le (s + 1))
  have hiff_r : IntegrableOn (fun r : ℝ ↦ r ^ (s + 1)) (Set.Ioo (0 : ℝ) 1) ↔ -2 < s := by
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
    constructor <;> intro h <;> linarith
  rw [← hiff_r]
  constructor
  · intro h
    refine ⟨(measurable_id.pow_const (s + 1)).aestronglyMeasurable, ?_⟩
    change (∫⁻ r in Set.Ioo (0 : ℝ) 1, ‖r ^ (s + 1)‖ₑ) < ⊤
    rw [hen_r]
    by_contra hnot
    have hlt : (∫⁻ x in (upperHalfUnitDisk : Set (EuclideanSpace ℝ (Fin 2))),
        ENNReal.ofReal (‖x‖ ^ s)) < ⊤ := by
      rw [← hen_Ω]
      exact h.2
    rw [setLIntegral_rpow_upperHalfUnitDisk s, top_le_iff.mp (le_of_not_gt hnot),
      ENNReal.top_mul hθ_ne_zero] at hlt
    exact lt_irrefl ⊤ hlt
  · intro hr
    refine ⟨(continuous_norm.measurable.pow_const s).aestronglyMeasurable, ?_⟩
    change (∫⁻ x in (upperHalfUnitDisk : Set (EuclideanSpace ℝ (Fin 2))), ‖‖x‖ ^ s‖ₑ) < ⊤
    rw [hen_Ω, setLIntegral_rpow_upperHalfUnitDisk s]
    exact ENNReal.mul_lt_top (by rw [← hen_r]; exact hr.2) hθ_lt_top

/-! ### `W^{1,2}` realization, weak harmonicity, and `W^{2,2}` breakdown -/

/-- `mixedCollisionHarmonicMode` belongs to `L²(Ω_+)`. -/
theorem memLp_mixedCollisionHarmonicMode :
    MemLp mixedCollisionHarmonicMode 2
      (volume.restrict (upperHalfUnitDisk : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have _ : IsFiniteMeasure (volume.restrict (upperHalfUnitDisk : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨by simpa using volume_upperHalfUnitDisk_lt_top⟩
  refine MemLp.of_bound
    continuous_mixedCollisionHarmonicMode.aestronglyMeasurable (1 : ℝ) ?_
  filter_upwards [ae_restrict_mem upperHalfUnitDisk.isOpen.measurableSet] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (mixedCollisionHarmonicMode_nonneg x)]
  exact mixedCollisionHarmonicMode_le_one_on_upperHalfUnitDisk hx

/-- The classical gradient `∇ u_{1/2}` belongs to `L²(Ω_+)`. -/
theorem memLp_gradient_mixedCollisionHarmonicMode :
    MemLp (gradient mixedCollisionHarmonicMode) 2
      (volume.restrict (upperHalfUnitDisk : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have hcont : ContinuousOn (gradient mixedCollisionHarmonicMode)
      (upperHalfUnitDisk : Set (EuclideanSpace ℝ (Fin 2))) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.continuous.comp_continuousOn
      ((contDiffOn_mixedCollisionHarmonicMode.of_le (by simp)).continuousOn_fderiv_of_isOpen
        upperHalfUnitDisk.isOpen le_rfl)
  have haesm : AEStronglyMeasurable (gradient mixedCollisionHarmonicMode)
      (volume.restrict (upperHalfUnitDisk : Set (EuclideanSpace ℝ (Fin 2)))) :=
    hcont.aestronglyMeasurable upperHalfUnitDisk.isOpen.measurableSet
  refine (memLp_two_iff_integrable_sq_norm haesm).mpr ?_
  have hint : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 4 : ℝ) * ‖x‖ ^ (-1 : ℝ))
      (upperHalfUnitDisk : Set (EuclideanSpace ℝ (Fin 2))) :=
    (integrableOn_rpow_upperHalfUnitDisk_iff.mpr (by norm_num)).const_mul (1 / 4 : ℝ)
  refine hint.congr ?_
  filter_upwards [ae_restrict_mem upperHalfUnitDisk.isOpen.measurableSet] with x hx
  rw [norm_gradient_mixedCollisionHarmonicMode_sq hx, Real.rpow_neg_one]

/-- Canonical first-order Sobolev realization of `mixedCollisionHarmonicMode` in
`W^{1,2}(Ω_+)`. -/
def mixedCollisionHarmonicW1p : W1p volume upperHalfUnitDisk 2 :=
  W1p.mk (memLp_mixedCollisionHarmonicMode.toLp mixedCollisionHarmonicMode)
    (memLp_gradient_mixedCollisionHarmonicMode.toLp (gradient mixedCollisionHarmonicMode)) <|
    (((hasWeakFDerivOn_gradient_of_contDiffOn
        (contDiffOn_mixedCollisionHarmonicMode.of_le (by simp))).congr_ae
        memLp_mixedCollisionHarmonicMode.coeFn_toLp.symm).congr_ae_deriv
      (memLp_gradient_mixedCollisionHarmonicMode.coeFn_toLp.mono fun _ hx ↦ by
        dsimp only
        rw [hx]))

/-- The value of `mixedCollisionHarmonicW1p` agrees almost everywhere on `Ω_+` with
`mixedCollisionHarmonicMode`. -/
theorem mixedCollisionHarmonicW1p_value_ae :
    (W1p.value mixedCollisionHarmonicW1p : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
      volume.restrict (upperHalfUnitDisk : Set (EuclideanSpace ℝ (Fin 2)))]
      mixedCollisionHarmonicMode := by
  rw [mixedCollisionHarmonicW1p, W1p.value_mk]
  exact memLp_mixedCollisionHarmonicMode.coeFn_toLp

/-- The weak gradient of `mixedCollisionHarmonicW1p` agrees almost everywhere on `Ω_+` with the
classical gradient `∇ u_{1/2}`. -/
theorem mixedCollisionHarmonicW1p_gradient_ae :
    (W1p.gradient mixedCollisionHarmonicW1p :
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =ᵐ[
      volume.restrict (upperHalfUnitDisk : Set (EuclideanSpace ℝ (Fin 2)))]
      gradient mixedCollisionHarmonicMode := by
  rw [mixedCollisionHarmonicW1p, W1p.gradient_mk]
  exact memLp_gradient_mixedCollisionHarmonicMode.coeFn_toLp

/-- `mixedCollisionHarmonicW1p` is a nonzero element of `W^{1,2}(Ω_+)`. -/
theorem mixedCollisionHarmonicW1p_ne_zero : mixedCollisionHarmonicW1p ≠ 0 := by
  intro hzero
  have hval_zero : W1p.value mixedCollisionHarmonicW1p = 0 := by
    rw [hzero, map_zero]
  have hae : mixedCollisionHarmonicMode =ᵐ[
      volume.restrict (upperHalfUnitDisk : Set (EuclideanSpace ℝ (Fin 2)))]
      (0 : EuclideanSpace ℝ (Fin 2) → ℝ) :=
    mixedCollisionHarmonicW1p_value_ae.symm.trans (by
      rw [hval_zero]
      exact Lp.coeFn_zero ℝ 2 _)
  have heq : Set.EqOn mixedCollisionHarmonicMode (0 : EuclideanSpace ℝ (Fin 2) → ℝ)
      (upperHalfUnitDisk : Set (EuclideanSpace ℝ (Fin 2))) :=
    Measure.eqOn_open_of_ae_eq hae upperHalfUnitDisk.isOpen
      continuous_mixedCollisionHarmonicMode.continuousOn continuousOn_const
  obtain ⟨x, hx⟩ := upperHalfUnitDisk_nonempty
  have hpos := mixedCollisionHarmonicMode_pos_of_mem hx
  have hx0 := heq hx
  simp only [Pi.zero_apply] at hx0
  linarith

/-- `mixedCollisionHarmonicW1p` is weakly harmonic on `upperHalfUnitDisk`:
`∫ ⟪∇ u_{1/2}, ∇ φ⟫ = 0` for every test function `φ : 𝓓(Ω_+, ℝ)`. -/
theorem mixedCollisionHarmonicW1p_weakHarmonic (φ : 𝓓(upperHalfUnitDisk, ℝ)) :
    ∫ x, ⟪W1p.gradient mixedCollisionHarmonicW1p x,
      gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ = 0 := by
  have hcomm :
      ∫ x, ⟪W1p.gradient mixedCollisionHarmonicW1p x,
        gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ =
      ∫ x, ⟪gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x,
        W1p.gradient mixedCollisionHarmonicW1p x⟫_ℝ :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ real_inner_comm _ _)
  have hval :
      ∫ x, Δ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x • W1p.value mixedCollisionHarmonicW1p x =
        ∫ x, Δ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x • mixedCollisionHarmonicMode x := by
    refine integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' upperHalfUnitDisk.isOpen.measurableSet).mp
      mixedCollisionHarmonicW1p_value_ae] with x hx
    by_cases hxΩ : x ∈ (upperHalfUnitDisk : Set (EuclideanSpace ℝ (Fin 2)))
    · rw [hx hxΩ]
    · rw [image_eq_zero_of_notMem_tsupport fun h' ↦
        hxΩ (φ.tsupport_subset (tsupport_laplacian_subset _ h'))]
      simp
  have hneg :=
    (W1p.hasWeakFDerivOn mixedCollisionHarmonicW1p).integral_laplacian_smul_eq_neg_integral_inner φ
  rw [hval, harmonicOnNhd_mixedCollisionHarmonicMode.integral_laplacian_smul_eq_zero φ] at hneg
  rw [hcomm]
  linarith

/-- The classical Hessian `D² u_{1/2}` does not belong to `L²(Ω_+)`. -/
theorem not_memLp_hessian_mixedCollisionHarmonicMode :
    ¬ MemLp (iteratedFDeriv ℝ 2 mixedCollisionHarmonicMode) 2
      (volume.restrict (upperHalfUnitDisk : Set (EuclideanSpace ℝ (Fin 2)))) := by
  intro hmem
  have hint_sq : Integrable (fun x ↦ ‖iteratedFDeriv ℝ 2 mixedCollisionHarmonicMode x‖ ^ 2)
      (volume.restrict (upperHalfUnitDisk : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  have hint_cube : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (-3 : ℝ))
      (upperHalfUnitDisk : Set (EuclideanSpace ℝ (Fin 2))) := by
    refine (hint_sq.const_mul (16 : ℝ)).mono'
      (continuous_norm.measurable.pow_const (-3 : ℝ)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem upperHalfUnitDisk.isOpen.measurableSet] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
    have hge := hessian_mixedCollisionHarmonicMode_norm_sq_ge hx
    linarith
  have hlt := integrableOn_rpow_upperHalfUnitDisk_iff.mp hint_cube
  norm_num at hlt

/-- **Zaremba mixed-boundary `W^{2,2}`-regularity breakdown under standard Lean axioms**: the
nonzero weak harmonic `W^{1,2}(Ω_+)` mode `mixedCollisionHarmonicW1p` admits no lift to
`W^{2,2}(Ω_+)` under `Wkp.lowerOrder 1`. -/
theorem not_exists_w2p_lift_mixedCollisionHarmonicW1p :
    ¬ ∃ U : Wkp volume upperHalfUnitDisk 2 2, Wkp.lowerOrder 1 U = mixedCollisionHarmonicW1p := by
  rintro ⟨U, hU⟩
  have hU_ae : (Wkp.value 2 U : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
      volume.restrict (upperHalfUnitDisk : Set (EuclideanSpace ℝ (Fin 2)))]
      mixedCollisionHarmonicMode := by
    rw [← Wkp.value_lowerOrder_one U, hU]
    exact mixedCollisionHarmonicW1p_value_ae
  have hmem := Wkp.memLp_iteratedFDeriv_of_contDiffOn 2 U
    (contDiffOn_mixedCollisionHarmonicMode.of_le (by simp)) hU_ae 2 le_rfl
  exact not_memLp_hessian_mixedCollisionHarmonicMode hmem

/-- Existential summary of the planar Zaremba corner sharpness counterexample: on
`upperHalfUnitDisk`, there exists a nonzero weak harmonic element of `W^{1,2}(Ω_+)` that admits
no lift to `W^{2,2}(Ω_+)`. -/
theorem exists_harmonic_w1p_not_w2p_upperHalfUnitDisk :
    ∃ u : W1p volume upperHalfUnitDisk 2,
      u ≠ 0 ∧
      (∀ φ : 𝓓(upperHalfUnitDisk, ℝ),
        ∫ x, ⟪W1p.gradient u x,
          gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ = 0) ∧
      ¬ ∃ U : Wkp volume upperHalfUnitDisk 2 2, Wkp.lowerOrder 1 U = u :=
  ⟨mixedCollisionHarmonicW1p, mixedCollisionHarmonicW1p_ne_zero,
    mixedCollisionHarmonicW1p_weakHarmonic, not_exists_w2p_lift_mixedCollisionHarmonicW1p⟩

end PaperLib.Analysis.PDE
