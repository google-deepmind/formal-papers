/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Bounds
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Family
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.OperatorTrace
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.RicciBounds
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Trace
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic

import PaperLib.Geometry.Riemannian.AsymptoticVolume
import PaperLib.Geometry.Riemannian.EikonalDescent
import PaperLib.Geometry.Riemannian.WeightedBishopGromov.SmoothCutoff
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary.Chart
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Weak
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Harmonic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Parabolicity of Riemannian Manifolds

This module defines parabolicity of Riemannian manifolds (the Liouville property for
bounded-above $C^2$ subharmonic functions) and establishes the classical geometric criteria for
parabolicity under standard Lean axioms:

1. Every compact preconnected boundaryless smooth Riemannian manifold is parabolic.
2. **Quadratic volume growth implies parabolicity** (Cheng–Yau 1975; Karp 1982; Grigor'yan 1985):
   if $(M, g)$ is a complete preconnected boundaryless smooth Riemannian manifold with basepoint
   $o \in M$ satisfying $\mathrm{Vol}_g(B(o, R)) \le C R^2$ for all $R \ge 1$, then $(M, g)$ is
   parabolic.
3. **Ahlfors–Blanc–Fiala–Huber theorem** (Ahlfors 1935; Blanc–Fiala 1942; Huber 1957): every
   complete preconnected boundaryless smooth Riemannian surface with nonnegative scalar (or
   sectional, or Ricci) curvature is parabolic.
4. **Sharpness in Euclidean space**: $\mathbb{R}^2$ is parabolic, whereas $\mathbb{R}^3$ is not
   parabolic, witnessed by the bounded-above strictly subharmonic function
   $u(x) = -(1 + \|x\|^2)^{-1/2}$.

## Main declarations

- `RiemannianGeometry.IsParabolic`, `RiemannianGeometry.isParabolic_def`,
  `RiemannianGeometry.isParabolic_iff`: definition and basic characterization of parabolicity.
- `RiemannianGeometry.IsParabolic.eq_const_of_subharmonic`,
  `RiemannianGeometry.IsParabolic.eq_const_of_superharmonic`,
  `RiemannianGeometry.IsParabolic.eq_const_of_harmonic_bddAbove`,
  `RiemannianGeometry.IsParabolic.eq_const_of_harmonic_bddBelow`: constancy consequences for
  bounded-above subharmonic, bounded-below superharmonic, and one-sided bounded harmonic functions.
- `RiemannianGeometry.isParabolic_of_subsingleton`,
  `RiemannianGeometry.isParabolic_of_compactSpace`: parabolicity of subsingleton and compact
  preconnected boundaryless smooth Riemannian manifolds.
- `RiemannianGeometry.isParabolic_of_quadratic_volume_growth`: parabolicity under quadratic
  geodesic-ball volume growth.
- `RiemannianGeometry.isParabolic_of_complete_surface_nonneg_ricci`,
  `RiemannianGeometry.isParabolic_of_complete_surface_nonneg_curvature`,
  `RiemannianGeometry.isParabolic_of_complete_surface_nonneg_sectionalCurvature`: parabolicity of
  complete preconnected boundaryless smooth Riemannian surfaces of nonnegative curvature.
- `RiemannianGeometry.isParabolic_euclideanSpace_two`,
  `RiemannianGeometry.not_isParabolic_euclideanSpace_three`: positive witness in dimension `2` and
  sharpness counterexample in dimension `3`.

## References

- A. Grigor'yan, *Analytic and geometric background of recurrence and non-explosion of the
  Brownian motion on Riemannian manifolds*, Bull. Amer. Math. Soc. (N.S.) 36 (1999), 135–249.
- A. Huber, *On subharmonic functions and differential geometry in the large*, Comment. Math.
  Helv. 32 (1957), 13–72.
- L. Karp, *Subharmonic functions on real and complex manifolds*, Math. Z. 179 (1982), 535–554.
* Luis J. Alias, Josue Melendez, Matias Navarro, Didier A. Solis, *Codimension two spacelike
  submanifolds into null hypersurfaces of generalized Robertson-Walker spacetimes*,
  arXiv:2508.13852 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set
open PaperLib.Geometry.Riemannian
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology

namespace RiemannianGeometry

/-! ### 1. Definition and Basic API -/

section Definition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- A `C²` Riemannian manifold `(M, g)` with `C¹` metric is **parabolic** if every bounded-above
`C²` subharmonic function (`Δ u ≥ 0`, with the analyst's convention `Δ = div ∘ grad`) is
constant. -/
def IsParabolic : Prop :=
  ∀ u : M → ℝ, ContMDiff I 𝓘(ℝ) 2 u →
    (∀ x, 0 ≤ TauCeti.Manifold.laplaceBeltrami I u x) →
    BddAbove (Set.range u) → ∀ x y : M, u x = u y

/-- Definitional unfolding of `RiemannianGeometry.IsParabolic`. -/
theorem isParabolic_def :
    IsParabolic I M =
      (∀ u : M → ℝ, ContMDiff I 𝓘(ℝ) 2 u →
        (∀ x, 0 ≤ TauCeti.Manifold.laplaceBeltrami I u x) →
        BddAbove (Set.range u) → ∀ x y : M, u x = u y) := by
  rw [IsParabolic]

/-- Characterization of `RiemannianGeometry.IsParabolic`. -/
@[simp, grind =]
theorem isParabolic_iff :
    IsParabolic I M ↔
      ∀ u : M → ℝ, ContMDiff I 𝓘(ℝ) 2 u →
        (∀ x, 0 ≤ TauCeti.Manifold.laplaceBeltrami I u x) →
        BddAbove (Set.range u) → ∀ x y : M, u x = u y :=
  Iff.rfl

variable {I M}

/-- On a parabolic Riemannian manifold, every bounded-above `C²` subharmonic function is
constant. -/
theorem IsParabolic.eq_const_of_subharmonic (hP : IsParabolic I M) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) 2 u) (hsub : ∀ x, 0 ≤ TauCeti.Manifold.laplaceBeltrami I u x)
    (hbdd : BddAbove (Set.range u)) (x y : M) :
    u x = u y :=
  hP u hu hsub hbdd x y

/-- On a parabolic Riemannian manifold, every bounded-below `C²` superharmonic function
(`Δ u ≤ 0`) is constant. -/
theorem IsParabolic.eq_const_of_superharmonic (hP : IsParabolic I M) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) 2 u) (hsup : ∀ x, TauCeti.Manifold.laplaceBeltrami I u x ≤ 0)
    (hbdd : BddBelow (Set.range u)) (x y : M) :
    u x = u y := by
  have hneg : (-u) x = (-u) y := by
    refine hP (-u) hu.neg (fun z ↦ ?_) ?_ x y
    · rw [TauCeti.Manifold.laplaceBeltrami_neg I hu z]
      exact neg_nonneg.mpr (hsup z)
    · obtain ⟨b, hb⟩ := hbdd
      refine ⟨-b, ?_⟩
      rintro _ ⟨z, rfl⟩
      exact neg_le_neg (hb ⟨z, rfl⟩)
  exact neg_injective hneg

/-- On a parabolic Riemannian manifold, every bounded-above `C²` harmonic function is constant. -/
theorem IsParabolic.eq_const_of_harmonic_bddAbove (hP : IsParabolic I M) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) 2 u) (hharm : ∀ x, TauCeti.Manifold.laplaceBeltrami I u x = 0)
    (hbdd : BddAbove (Set.range u)) (x y : M) :
    u x = u y :=
  hP.eq_const_of_subharmonic hu (fun z ↦ (hharm z).ge) hbdd x y

/-- On a parabolic Riemannian manifold, every bounded-below `C²` harmonic function is constant. -/
theorem IsParabolic.eq_const_of_harmonic_bddBelow (hP : IsParabolic I M) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) 2 u) (hharm : ∀ x, TauCeti.Manifold.laplaceBeltrami I u x = 0)
    (hbdd : BddBelow (Set.range u)) (x y : M) :
    u x = u y :=
  hP.eq_const_of_superharmonic hu (fun z ↦ (hharm z).le) hbdd x y

/-- Every subsingleton (in particular, empty or one-point) `C²` Riemannian manifold is
parabolic. -/
theorem isParabolic_of_subsingleton [Subsingleton M] : IsParabolic I M :=
  fun _ _ _ _ x y ↦ congrArg _ (Subsingleton.elim x y)

end Definition

/-! ### 2. Compact Manifolds Are Parabolic -/

section Compact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [PreconnectedSpace M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- Every compact preconnected boundaryless smooth Riemannian manifold (with `C¹` metric) is
parabolic. -/
theorem isParabolic_of_compactSpace : IsParabolic I M := by
  intro u hu hsub _ x y
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  have _ : IsContinuousRiemannianBundle E (fun z : M ↦ TangentSpace I z) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)
  have hcont : Continuous (TauCeti.Manifold.laplaceBeltrami I u) :=
    TauCeti.Manifold.continuous_laplaceBeltrami hu
  have hint : ∫ z, TauCeti.Manifold.laplaceBeltrami I u z ∂TauCeti.riemannianVolume I M = 0 :=
    TauCeti.Manifold.integral_laplaceBeltrami_eq_zero hu (HasCompactSupport.of_compactSpace u)
  have hae : TauCeti.Manifold.laplaceBeltrami I u =ᵐ[TauCeti.riemannianVolume I M] 0 :=
    (integral_eq_zero_iff_of_nonneg hsub
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hint
  have hΔ0 : ∀ z, TauCeti.Manifold.laplaceBeltrami I u z = 0 := fun z ↦
    congrFun ((hcont.ae_eq_iff_eq _ continuous_zero).mp hae) z
  exact TauCeti.Manifold.apply_eq_of_laplaceBeltrami_eq_zero hu hΔ0 x y

end Compact

/-! ### 3. Quadratic Volume Growth Implies Parabolicity -/

section QuadraticVolumeGrowth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

omit [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M] in
/-- For a `C²` subharmonic function `u`, `v = exp ∘ u` is `C²`, strictly positive, and
subharmonic. -/
private lemma contMDiff_and_laplaceBeltrami_exp_nonneg {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) 2 u) (hsub : ∀ x, 0 ≤ TauCeti.Manifold.laplaceBeltrami I u x) :
    ContMDiff I 𝓘(ℝ) 2 (Real.exp ∘ u) ∧
      ∀ x, 0 ≤ TauCeti.Manifold.laplaceBeltrami I (Real.exp ∘ u) x := by
  refine ⟨(Real.contDiff_exp.of_le le_top).contMDiff.comp hu, fun x ↦ ?_⟩
  rw [TauCeti.Manifold.laplaceBeltrami_comp I isOpen_univ
    (Real.contDiff_exp.of_le le_top).contDiffOn hu (fun _ ↦ mem_univ _) x,
    Real.deriv_exp, Real.deriv_exp]
  exact add_nonneg (mul_nonneg (Real.exp_pos _).le (hsub x))
    (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))

omit [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] in
/-- If `φ` has compact support, then `x ↦ v x ^ 2 * ‖∇φ x‖²` has compact support. -/
private lemma hasCompactSupport_sq_mul_norm_sq_mgradient {v φ : M → ℝ}
    (hφ_supp : HasCompactSupport φ) :
    HasCompactSupport (fun x ↦ v x ^ 2 * ‖TauCeti.Manifold.mgradient I φ x‖ ^ 2) := by
  refine HasCompactSupport.of_support_subset_isCompact hφ_supp fun x hx ↦ ?_
  by_contra hnot
  have hgrad0 : TauCeti.Manifold.mgradient I φ x = 0 :=
    TauCeti.Manifold.mgradient_eq_zero_iff.mpr
      ((notMem_tsupport_iff_eventuallyEq.mp hnot).mvfderiv_eq.trans mvfderiv_zero)
  exact hx (by simp [hgrad0])

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] in
/-- Integrability of the three energy integrands associated to a `C²` function `v` and a
compactly supported `C^∞` cutoff `φ`. -/
private lemma integrable_caccioppoli_terms {v φ : M → ℝ}
    (hv : ContMDiff I 𝓘(ℝ) 2 v) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hφ_supp : HasCompactSupport φ) :
    Integrable (fun x ↦ φ x ^ 2 * ‖TauCeti.Manifold.mgradient I v x‖ ^ 2)
        (TauCeti.riemannianVolume I M) ∧
      Integrable (fun x ↦ -(2 * φ x * v x *
          inner ℝ (TauCeti.Manifold.mgradient I φ x) (TauCeti.Manifold.mgradient I v x)))
        (TauCeti.riemannianVolume I M) ∧
      Integrable (fun x ↦ v x ^ 2 * ‖TauCeti.Manifold.mgradient I φ x‖ ^ 2)
        (TauCeti.riemannianVolume I M) := by
  have hφ1 : ContMDiff I 𝓘(ℝ) 1 φ := hφ.of_le (by simp)
  have hv1 : ContMDiff I 𝓘(ℝ) 1 v := hv.of_le one_le_two
  have hφ2_supp : HasCompactSupport (fun x ↦ φ x ^ 2) :=
    HasCompactSupport.of_support_subset_isCompact hφ_supp fun x hx ↦
      subset_tsupport _ fun h0 ↦ hx (by simp [h0])
  refine ⟨((hφ.continuous.pow 2).mul
      (TauCeti.Manifold.continuous_norm_sq_mgradient hv1)).integrable_of_hasCompactSupport
        hφ2_supp.mul_right, ?_, ?_⟩
  · have hsupp : HasCompactSupport (fun x ↦ -(2 * φ x * v x *
        inner ℝ (TauCeti.Manifold.mgradient I φ x) (TauCeti.Manifold.mgradient I v x))) :=
      (((hφ_supp.mul_left (f := fun _ ↦ (2 : ℝ))).mul_right).mul_right).neg
    exact ((((continuous_const.mul hφ.continuous).mul hv.continuous).mul
      (TauCeti.Manifold.continuous_inner_mgradient hφ1 hv1)).neg).integrable_of_hasCompactSupport
        hsupp
  · exact ((hv.continuous.pow 2).mul
      (TauCeti.Manifold.continuous_norm_sq_mgradient hφ1)).integrable_of_hasCompactSupport
        (hasCompactSupport_sq_mul_norm_sq_mgradient hφ_supp)

omit [IsRiemannianManifold I M] in
/-- Caccioppoli-type integration-by-parts inequality for a positive `C²` subharmonic function `v`
and a compactly supported `C^∞` cutoff `φ`:
`∫ φ² ‖∇v‖² ≤ ∫ -(2 φ v ⟪∇φ, ∇v⟫)`. -/
private lemma integral_sq_mul_norm_sq_mgradient_le [SigmaCompactSpace M]
    {v φ : M → ℝ} (hv : ContMDiff I 𝓘(ℝ) 2 v) (hv_pos : ∀ x, 0 < v x)
    (hv_sub : ∀ x, 0 ≤ TauCeti.Manifold.laplaceBeltrami I v x)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hφ_supp : HasCompactSupport φ) :
    ∫ x, φ x ^ 2 * ‖TauCeti.Manifold.mgradient I v x‖ ^ 2 ∂TauCeti.riemannianVolume I M ≤
      ∫ x, -(2 * φ x * v x *
          inner ℝ (TauCeti.Manifold.mgradient I φ x) (TauCeti.Manifold.mgradient I v x))
        ∂TauCeti.riemannianVolume I M := by
  let μ := TauCeti.riemannianVolume I M
  have hφ1 : ContMDiff I 𝓘(ℝ) 1 φ := hφ.of_le (by simp)
  have hv1 : ContMDiff I 𝓘(ℝ) 1 v := hv.of_le one_le_two
  have hφ_md : MDifferentiable I 𝓘(ℝ) φ := hφ1.mdifferentiable one_ne_zero
  have hv_md : MDifferentiable I 𝓘(ℝ) v := hv1.mdifferentiable one_ne_zero
  let f : M → ℝ := fun x ↦ φ x ^ 2 * v x
  have hf1 : ContMDiff I 𝓘(ℝ) 1 f := (hφ1.pow 2).mul hv1
  have hφ2_supp : HasCompactSupport (fun x ↦ φ x ^ 2) :=
    HasCompactSupport.of_support_subset_isCompact hφ_supp fun x hx ↦
      subset_tsupport _ fun h0 ↦ hx (by simp [h0])
  have hf_supp : HasCompactSupport f := hφ2_supp.mul_right
  have hgreen := TauCeti.Manifold.integral_mul_laplaceBeltrami hf1 hf_supp hv
  have hnonneg : 0 ≤ ∫ x, f x * TauCeti.Manifold.laplaceBeltrami I v x ∂μ :=
    integral_nonneg fun x ↦
      mul_nonneg (mul_nonneg (sq_nonneg (φ x)) (hv_pos x).le) (hv_sub x)
  have hinner_eq : ∀ x : M,
      inner ℝ (TauCeti.Manifold.mgradient I f x) (TauCeti.Manifold.mgradient I v x) =
        φ x ^ 2 * ‖TauCeti.Manifold.mgradient I v x‖ ^ 2 +
          2 * φ x * v x *
            inner ℝ (TauCeti.Manifold.mgradient I φ x) (TauCeti.Manifold.mgradient I v x) := by
    intro x
    have hgrad_sq : TauCeti.Manifold.mgradient I (φ ^ 2) x =
        (2 * φ x) • TauCeti.Manifold.mgradient I φ x := by
      have hmul := congrFun (TauCeti.Manifold.mgradient_mul hφ_md hφ_md) x
      have hsq_fn : (φ ^ 2 : M → ℝ) = φ * φ := funext fun y ↦ sq (φ y)
      rw [hsq_fn, hmul]
      simp only [two_mul, add_smul]
    have hf_eq : f = (φ ^ 2) * v := funext fun _ ↦ rfl
    have hgrad_f : TauCeti.Manifold.mgradient I f x =
        (φ x ^ 2) • TauCeti.Manifold.mgradient I v x +
          v x • ((2 * φ x) • TauCeti.Manifold.mgradient I φ x) := by
      rw [hf_eq, congrFun (TauCeti.Manifold.mgradient_mul (hφ_md.pow 2) hv_md) x, hgrad_sq]
      rfl
    rw [hgrad_f, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_smul_left, real_inner_smul_left]
    ring
  obtain ⟨hint1, hint_neg2, -⟩ := integrable_caccioppoli_terms hv hφ hφ_supp
  have hint2 : Integrable (fun x ↦ 2 * φ x * v x *
      inner ℝ (TauCeti.Manifold.mgradient I φ x) (TauCeti.Manifold.mgradient I v x)) μ :=
    hint_neg2.neg.congr (Filter.Eventually.of_forall fun _ ↦ neg_neg _)
  have hsum_le :
      ∫ x, φ x ^ 2 * ‖TauCeti.Manifold.mgradient I v x‖ ^ 2 ∂μ +
        ∫ x, 2 * φ x * v x *
          inner ℝ (TauCeti.Manifold.mgradient I φ x) (TauCeti.Manifold.mgradient I v x) ∂μ ≤ 0 := by
    rw [← integral_add hint1 hint2]
    have hcongr :
        ∫ x, inner ℝ (TauCeti.Manifold.mgradient I f x) (TauCeti.Manifold.mgradient I v x) ∂μ =
          ∫ x, (φ x ^ 2 * ‖TauCeti.Manifold.mgradient I v x‖ ^ 2 +
            2 * φ x * v x *
              inner ℝ (TauCeti.Manifold.mgradient I φ x) (TauCeti.Manifold.mgradient I v x)) ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall hinner_eq)
    rw [← hcongr]
    linarith
  rw [integral_neg]
  linarith

omit [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] in
/-- A smooth cutoff equal to `1` on `B(o, R)` with `tsupport φ ⊆ B(o, 2R)` has vanishing gradient
outside the annulus `B(o, 2R) \ B(o, R)`. -/
private lemma mgradient_eq_zero_of_notMem_annulus {o : M} {R : ℝ} {φ : M → ℝ}
    (hφ_tsupp : tsupport φ ⊆ Metric.ball o (2 * R))
    (hφ_one : ∀ x ∈ Metric.ball o R, φ x = 1)
    {x : M} (hx : x ∉ Metric.ball o (2 * R) \ Metric.ball o R) :
    TauCeti.Manifold.mgradient I φ x = 0 := by
  rw [TauCeti.Manifold.mgradient_eq_zero_iff]
  by_cases hx2 : x ∈ Metric.ball o (2 * R)
  · have hx1 : x ∈ Metric.ball o R := by
      by_contra hnot
      exact hx ⟨hx2, hnot⟩
    have hev : φ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx1) hφ_one
    exact hev.mvfderiv_eq.trans (mvfderiv_const (I := I) (c := (1 : ℝ)))
  · have hxts : x ∉ tsupport φ := fun hts ↦ hx2 (hφ_tsupp hts)
    exact (notMem_tsupport_iff_eventuallyEq.mp hxts).mvfderiv_eq.trans mvfderiv_zero

/-- Cutoff energy bound under quadratic ball volume growth: if `Vol(B(o, 2R)) ≤ C (2R)^2`,
`0 < v ≤ Mv`, `tsupport φ ⊆ B(o, 2R)`, and `‖∇φ‖ ≤ 5 / R`, then
`∫ v² ‖∇φ‖² ≤ 100 C Mv²`. -/
private lemma integral_sq_mul_norm_sq_mgradient_cutoff_le [CompleteSpace M]
    {o : M} {C Mv R : ℝ} (hR : 1 ≤ R)
    (hvol : ∀ r : ℝ, 1 ≤ r → (TauCeti.riemannianVolume I M (Metric.ball o r)).toReal ≤ C * r ^ 2)
    {v φ : M → ℝ} (hv : ContMDiff I 𝓘(ℝ) 2 v) (hv_pos : ∀ x, 0 < v x)
    (hv_le : ∀ x, v x ≤ Mv) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hφ_supp : HasCompactSupport φ)
    (hφ_tsupp : tsupport φ ⊆ Metric.ball o (2 * R))
    (hφ_grad : ∀ x, ‖TauCeti.Manifold.mgradient I φ x‖ ≤ 5 / R) :
    ∫ x, v x ^ 2 * ‖TauCeti.Manifold.mgradient I φ x‖ ^ 2 ∂TauCeti.riemannianVolume I M ≤
      100 * C * Mv ^ 2 := by
  have _ : ProperSpace M := TauCeti.Manifold.properSpace_of_completeSpace I
  let μ := TauCeti.riemannianVolume I M
  have hR_pos : 0 < R := by linarith
  obtain ⟨-, -, hint⟩ := integrable_caccioppoli_terms hv hφ hφ_supp
  have hcompl : ∀ x ∉ Metric.ball o (2 * R),
      v x ^ 2 * ‖TauCeti.Manifold.mgradient I φ x‖ ^ 2 = 0 := fun x hx ↦ by
    have hxts : x ∉ tsupport φ := fun hts ↦ hx (hφ_tsupp hts)
    have hgrad0 : TauCeti.Manifold.mgradient I φ x = 0 :=
      TauCeti.Manifold.mgradient_eq_zero_iff.mpr
        ((notMem_tsupport_iff_eventuallyEq.mp hxts).mvfderiv_eq.trans mvfderiv_zero)
    simp [hgrad0]
  have hpt : ∀ x : M, v x ^ 2 * ‖TauCeti.Manifold.mgradient I φ x‖ ^ 2 ≤ Mv ^ 2 * (5 / R) ^ 2 := by
    intro x
    have hv2 : v x ^ 2 ≤ Mv ^ 2 := sq_le_sq' (by linarith [hv_pos x, hv_le x]) (hv_le x)
    have hg2 : ‖TauCeti.Manifold.mgradient I φ x‖ ^ 2 ≤ (5 / R) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (TauCeti.Manifold.mgradient I φ x), hφ_grad x])
        (hφ_grad x)
    exact mul_le_mul hv2 hg2 (sq_nonneg _) (sq_nonneg _)
  have hconst_int : IntegrableOn (fun _ : M ↦ Mv ^ 2 * (5 / R) ^ 2) (Metric.ball o (2 * R)) μ :=
    integrableOn_const (hs := measure_ball_lt_top.ne)
  calc ∫ x, v x ^ 2 * ‖TauCeti.Manifold.mgradient I φ x‖ ^ 2 ∂μ
      = ∫ x in Metric.ball o (2 * R),
          v x ^ 2 * ‖TauCeti.Manifold.mgradient I φ x‖ ^ 2 ∂μ :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero hcompl).symm
    _ ≤ ∫ _ in Metric.ball o (2 * R), (Mv ^ 2 * (5 / R) ^ 2) ∂μ :=
        setIntegral_mono_on hint.integrableOn hconst_int Metric.isOpen_ball.measurableSet
          fun x _ ↦ hpt x
    _ = (μ (Metric.ball o (2 * R))).toReal * (Mv ^ 2 * (5 / R) ^ 2) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def]
    _ ≤ (C * (2 * R) ^ 2) * (Mv ^ 2 * (5 / R) ^ 2) :=
        mul_le_mul_of_nonneg_right (hvol (2 * R) (by linarith)) (by positivity)
    _ = 100 * C * Mv ^ 2 := by
        field_simp [hR_pos.ne']
        ring

/-- Uniform ball-energy bound for a positive bounded `C²` subharmonic function `v` under quadratic
volume growth: `∫_{B(o, R)} ‖∇v‖² ≤ 400 C Mv²` for every `R ≥ 1`. -/
private lemma setIntegral_ball_norm_sq_mgradient_le [CompleteSpace M]
    {o : M} {C Mv R : ℝ} (hR : 1 ≤ R)
    (hvol : ∀ r : ℝ, 1 ≤ r → (TauCeti.riemannianVolume I M (Metric.ball o r)).toReal ≤ C * r ^ 2)
    {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ) 2 v) (hv_pos : ∀ x, 0 < v x)
    (hv_le : ∀ x, v x ≤ Mv) (hv_sub : ∀ x, 0 ≤ TauCeti.Manifold.laplaceBeltrami I v x) :
    ∫ z in Metric.ball o R, ‖TauCeti.Manifold.mgradient I v z‖ ^ 2 ∂TauCeti.riemannianVolume I M ≤
      400 * C * Mv ^ 2 := by
  have _ : ProperSpace M := TauCeti.Manifold.properSpace_of_completeSpace I
  let μ := TauCeti.riemannianVolume I M
  obtain ⟨φ, hφ, hφ_supp, hφ_tsupp, hφ_01, hφ_one, hφ_grad⟩ :=
    TauCeti.Manifold.exists_smooth_cutoff_ball (I := I) o (r := R) (R := 2 * R) (by linarith)
  have hφ_grad' : ∀ z, ‖TauCeti.Manifold.mgradient I φ z‖ ≤ 5 / R := fun z ↦ by
    simpa only [show 2 * R - R = R by ring] using hφ_grad z
  obtain ⟨hint_φ2, hint_rhs, hint_cut⟩ := integrable_caccioppoli_terms hv hφ hφ_supp
  have hcacc := integral_sq_mul_norm_sq_mgradient_le hv hv_pos hv_sub hφ hφ_supp
  have hamgm : ∀ z : M,
      -(2 * φ z * v z *
        inner ℝ (TauCeti.Manifold.mgradient I φ z) (TauCeti.Manifold.mgradient I v z)) ≤
        (1 / 2 : ℝ) * (φ z ^ 2 * ‖TauCeti.Manifold.mgradient I v z‖ ^ 2) +
          2 * (v z ^ 2 * ‖TauCeti.Manifold.mgradient I φ z‖ ^ 2) := fun z ↦ by
    have hcs : -inner ℝ (TauCeti.Manifold.mgradient I φ z) (TauCeti.Manifold.mgradient I v z) ≤
        ‖TauCeti.Manifold.mgradient I φ z‖ * ‖TauCeti.Manifold.mgradient I v z‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    have h1 := mul_le_mul_of_nonneg_left hcs
      (mul_nonneg (mul_nonneg zero_le_two (hφ_01 z).1) (hv_pos z).le)
    have hsq := sq_nonneg (φ z * ‖TauCeti.Manifold.mgradient I v z‖ -
      2 * (v z * ‖TauCeti.Manifold.mgradient I φ z‖))
    linarith
  have hint_le :
      ∫ z, -(2 * φ z * v z *
          inner ℝ (TauCeti.Manifold.mgradient I φ z) (TauCeti.Manifold.mgradient I v z)) ∂μ ≤
        (1 / 2 : ℝ) * ∫ z, φ z ^ 2 * ‖TauCeti.Manifold.mgradient I v z‖ ^ 2 ∂μ +
          2 * ∫ z, v z ^ 2 * ‖TauCeti.Manifold.mgradient I φ z‖ ^ 2 ∂μ := by
    calc ∫ z, -(2 * φ z * v z *
            inner ℝ (TauCeti.Manifold.mgradient I φ z) (TauCeti.Manifold.mgradient I v z)) ∂μ
        ≤ ∫ z, ((1 / 2 : ℝ) * (φ z ^ 2 * ‖TauCeti.Manifold.mgradient I v z‖ ^ 2) +
            2 * (v z ^ 2 * ‖TauCeti.Manifold.mgradient I φ z‖ ^ 2)) ∂μ :=
          integral_mono hint_rhs ((hint_φ2.const_mul (1 / 2 : ℝ)).add (hint_cut.const_mul 2)) hamgm
      _ = (1 / 2 : ℝ) * ∫ z, φ z ^ 2 * ‖TauCeti.Manifold.mgradient I v z‖ ^ 2 ∂μ +
            2 * ∫ z, v z ^ 2 * ‖TauCeti.Manifold.mgradient I φ z‖ ^ 2 ∂μ := by
          rw [integral_add (hint_φ2.const_mul (1 / 2 : ℝ)) (hint_cut.const_mul 2),
            integral_const_mul, integral_const_mul]
  have hcut_bd := integral_sq_mul_norm_sq_mgradient_cutoff_le hR hvol hv hv_pos hv_le
    hφ hφ_supp hφ_tsupp hφ_grad'
  have hball_le_φ2 :
      ∫ z in Metric.ball o R, ‖TauCeti.Manifold.mgradient I v z‖ ^ 2 ∂μ ≤
        ∫ z, φ z ^ 2 * ‖TauCeti.Manifold.mgradient I v z‖ ^ 2 ∂μ := by
    have h1 : ∫ z in Metric.ball o R, ‖TauCeti.Manifold.mgradient I v z‖ ^ 2 ∂μ =
        ∫ z in Metric.ball o R, φ z ^ 2 * ‖TauCeti.Manifold.mgradient I v z‖ ^ 2 ∂μ :=
      setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z hz ↦ by
        rw [hφ_one z hz, one_pow, one_mul]
    rw [h1]
    exact setIntegral_le_integral hint_φ2
      (Filter.Eventually.of_forall fun z ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
  linarith

/-- Weighted annulus estimate for an integrable Dirichlet energy `g = ‖∇v‖²`:
for every `R ≥ 1` and `t > 0`,
`∫_{B(o, R)} g ≤ t ∫_{B(o, R)ᶜ} g + t⁻¹ (100 C Mv²)`. -/
private lemma setIntegral_ball_le_weighted_compl [CompleteSpace M]
    {o : M} {C Mv R t : ℝ} (hR : 1 ≤ R) (ht : 0 < t)
    (hvol : ∀ r : ℝ, 1 ≤ r → (TauCeti.riemannianVolume I M (Metric.ball o r)).toReal ≤ C * r ^ 2)
    {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ) 2 v) (hv_pos : ∀ x, 0 < v x)
    (hv_le : ∀ x, v x ≤ Mv) (hv_sub : ∀ x, 0 ≤ TauCeti.Manifold.laplaceBeltrami I v x)
    (hg_int : Integrable (fun z ↦ ‖TauCeti.Manifold.mgradient I v z‖ ^ 2)
      (TauCeti.riemannianVolume I M)) :
    ∫ z in Metric.ball o R, ‖TauCeti.Manifold.mgradient I v z‖ ^ 2 ∂TauCeti.riemannianVolume I M ≤
      t * ∫ z in (Metric.ball o R)ᶜ, ‖TauCeti.Manifold.mgradient I v z‖ ^ 2
        ∂TauCeti.riemannianVolume I M + t⁻¹ * (100 * C * Mv ^ 2) := by
  have _ : ProperSpace M := TauCeti.Manifold.properSpace_of_completeSpace I
  let μ := TauCeti.riemannianVolume I M
  let g : M → ℝ := fun z ↦ ‖TauCeti.Manifold.mgradient I v z‖ ^ 2
  obtain ⟨φ, hφ, hφ_supp, hφ_tsupp, hφ_01, hφ_one, hφ_grad⟩ :=
    TauCeti.Manifold.exists_smooth_cutoff_ball (I := I) o (r := R) (R := 2 * R) (by linarith)
  have hφ_grad' : ∀ z, ‖TauCeti.Manifold.mgradient I φ z‖ ≤ 5 / R := fun z ↦ by
    simpa only [show 2 * R - R = R by ring] using hφ_grad z
  obtain ⟨hint_φ2, hint_rhs, hint_cut⟩ := integrable_caccioppoli_terms hv hφ hφ_supp
  have hcacc := integral_sq_mul_norm_sq_mgradient_le hv hv_pos hv_sub hφ hφ_supp
  have hball_le_φ2 : ∫ z in Metric.ball o R, g z ∂μ ≤ ∫ z, φ z ^ 2 * g z ∂μ := by
    have h1 : ∫ z in Metric.ball o R, g z ∂μ = ∫ z in Metric.ball o R, φ z ^ 2 * g z ∂μ :=
      setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z hz ↦ by
        rw [hφ_one z hz, one_pow, one_mul]
    rw [h1]
    exact setIntegral_le_integral hint_φ2
      (Filter.Eventually.of_forall fun z ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
  let A : Set M := Metric.ball o (2 * R) \ Metric.ball o R
  have hA_meas : MeasurableSet A :=
    Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet
  have hrhs_eq_A :
      ∫ z, -(2 * φ z * v z *
        inner ℝ (TauCeti.Manifold.mgradient I φ z) (TauCeti.Manifold.mgradient I v z)) ∂μ =
      ∫ z in A, -(2 * φ z * v z *
        inner ℝ (TauCeti.Manifold.mgradient I φ z) (TauCeti.Manifold.mgradient I v z)) ∂μ := by
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ ?_
    rw [mgradient_eq_zero_of_notMem_annulus hφ_tsupp hφ_one hz, inner_zero_left, mul_zero,
      neg_zero]
  have hpt_A : ∀ z ∈ A,
      -(2 * φ z * v z *
        inner ℝ (TauCeti.Manifold.mgradient I φ z) (TauCeti.Manifold.mgradient I v z)) ≤
      t * g z + t⁻¹ * (v z ^ 2 * ‖TauCeti.Manifold.mgradient I φ z‖ ^ 2) := fun z _ ↦ by
    have hcs : -inner ℝ (TauCeti.Manifold.mgradient I φ z) (TauCeti.Manifold.mgradient I v z) ≤
        ‖TauCeti.Manifold.mgradient I φ z‖ * ‖TauCeti.Manifold.mgradient I v z‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    have h1 := mul_le_mul_of_nonneg_left hcs
      (mul_nonneg (mul_nonneg zero_le_two (hφ_01 z).1) (hv_pos z).le)
    have hφ_le1 : φ z ^ 2 * g z ≤ g z := by
      have hsq1 : φ z ^ 2 ≤ 1 := by nlinarith [(hφ_01 z).1, (hφ_01 z).2]
      nlinarith [sq_nonneg ‖TauCeti.Manifold.mgradient I v z‖]
    have hsq := sq_nonneg (t * (φ z * ‖TauCeti.Manifold.mgradient I v z‖) -
      (v z * ‖TauCeti.Manifold.mgradient I φ z‖))
    have hmul : 2 * t * (φ z * ‖TauCeti.Manifold.mgradient I v z‖) *
          (v z * ‖TauCeti.Manifold.mgradient I φ z‖) ≤
        t ^ 2 * (φ z ^ 2 * g z) + v z ^ 2 * ‖TauCeti.Manifold.mgradient I φ z‖ ^ 2 := by
      dsimp only [g]; linarith
    have hdiv := div_le_div_of_nonneg_right hmul ht.le
    have hl : 2 * t * (φ z * ‖TauCeti.Manifold.mgradient I v z‖) *
        (v z * ‖TauCeti.Manifold.mgradient I φ z‖) / t =
        2 * (φ z * ‖TauCeti.Manifold.mgradient I v z‖) *
          (v z * ‖TauCeti.Manifold.mgradient I φ z‖) := by field_simp [ht.ne']
    have hr : (t ^ 2 * (φ z ^ 2 * g z) + v z ^ 2 * ‖TauCeti.Manifold.mgradient I φ z‖ ^ 2) / t =
        t * (φ z ^ 2 * g z) + t⁻¹ * (v z ^ 2 * ‖TauCeti.Manifold.mgradient I φ z‖ ^ 2) := by
      field_simp [ht.ne']
    nlinarith
  have hA_le :
      ∫ z in A, -(2 * φ z * v z *
        inner ℝ (TauCeti.Manifold.mgradient I φ z) (TauCeti.Manifold.mgradient I v z)) ∂μ ≤
      t * ∫ z in A, g z ∂μ +
        t⁻¹ * ∫ z in A, v z ^ 2 * ‖TauCeti.Manifold.mgradient I φ z‖ ^ 2 ∂μ := by
    calc ∫ z in A, -(2 * φ z * v z *
            inner ℝ (TauCeti.Manifold.mgradient I φ z) (TauCeti.Manifold.mgradient I v z)) ∂μ
        ≤ ∫ z in A, (t * g z + t⁻¹ * (v z ^ 2 * ‖TauCeti.Manifold.mgradient I φ z‖ ^ 2)) ∂μ :=
          setIntegral_mono_on hint_rhs.integrableOn
            ((hg_int.integrableOn.const_mul t).fun_add (hint_cut.integrableOn.const_mul t⁻¹))
            hA_meas hpt_A
      _ = t * ∫ z in A, g z ∂μ +
            t⁻¹ * ∫ z in A, v z ^ 2 * ‖TauCeti.Manifold.mgradient I φ z‖ ^ 2 ∂μ := by
          rw [integral_add (hg_int.integrableOn.const_mul t) (hint_cut.integrableOn.const_mul t⁻¹),
            integral_const_mul, integral_const_mul]
  have hA_g : ∫ z in A, g z ∂μ ≤ ∫ z in (Metric.ball o R)ᶜ, g z ∂μ :=
    setIntegral_mono_set hg_int.integrableOn (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Filter.Eventually.of_forall fun _ hz ↦ hz.2)
  have hA_cut :
      ∫ z in A, v z ^ 2 * ‖TauCeti.Manifold.mgradient I φ z‖ ^ 2 ∂μ ≤ 100 * C * Mv ^ 2 :=
    (setIntegral_le_integral hint_cut (Filter.Eventually.of_forall fun _ ↦
      mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans
      (integral_sq_mul_norm_sq_mgradient_cutoff_le hR hvol hv hv_pos hv_le hφ hφ_supp
        hφ_tsupp hφ_grad')
  calc ∫ z in Metric.ball o R, g z ∂μ
      ≤ ∫ z, φ z ^ 2 * g z ∂μ := hball_le_φ2
    _ ≤ ∫ z in A, -(2 * φ z * v z *
          inner ℝ (TauCeti.Manifold.mgradient I φ z) (TauCeti.Manifold.mgradient I v z)) ∂μ :=
        hrhs_eq_A ▸ hcacc
    _ ≤ t * ∫ z in A, g z ∂μ +
          t⁻¹ * ∫ z in A, v z ^ 2 * ‖TauCeti.Manifold.mgradient I φ z‖ ^ 2 ∂μ := hA_le
    _ ≤ t * ∫ z in (Metric.ball o R)ᶜ, g z ∂μ + t⁻¹ * (100 * C * Mv ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hA_g ht.le)
          (mul_le_mul_of_nonneg_left hA_cut (inv_nonneg.mpr ht.le))

/-- **Parabolicity under quadratic volume growth** (Cheng–Yau 1975; Karp 1982; Grigor'yan 1985):
if `(M, g)` is a complete preconnected boundaryless smooth Riemannian manifold with basepoint
`o : M` such that `Vol_g(B(o, R)) ≤ C R²` for all `R ≥ 1`, then `(M, g)` is parabolic. -/
theorem isParabolic_of_quadratic_volume_growth [CompleteSpace M] [PreconnectedSpace M]
    (o : M) {C : ℝ}
    (hvol : ∀ R : ℝ, 1 ≤ R →
      (TauCeti.riemannianVolume I M (Metric.ball o R)).toReal ≤ C * R ^ 2) :
    IsParabolic I M := by
  have _ : ProperSpace M := TauCeti.Manifold.properSpace_of_completeSpace I
  let μ := TauCeti.riemannianVolume I M
  have hC_nn : 0 ≤ C := by
    have h1 := hvol 1 le_rfl
    have hnn : 0 ≤ (μ (Metric.ball o 1)).toReal := ENNReal.toReal_nonneg
    linarith
  intro u hu hsub hbdd x y
  obtain ⟨B, hB⟩ := hbdd
  let v : M → ℝ := Real.exp ∘ u
  let Mv : ℝ := Real.exp B
  obtain ⟨hv, hv_sub⟩ := contMDiff_and_laplaceBeltrami_exp_nonneg hu hsub
  have hv_pos : ∀ z, 0 < v z := fun z ↦ Real.exp_pos (u z)
  have hv_le : ∀ z, v z ≤ Mv := fun z ↦ Real.exp_le_exp.mpr (hB ⟨z, rfl⟩)
  let g : M → ℝ := fun z ↦ ‖TauCeti.Manifold.mgradient I v z‖ ^ 2
  have hg_cont : Continuous g := TauCeti.Manifold.continuous_norm_sq_mgradient (hv.of_le one_le_two)
  have hg_nn : ∀ z, 0 ≤ g z := fun z ↦ sq_nonneg _
  -- Step 1: Global integrability of `g = ‖∇v‖²` via monotone convergence on geodesic balls.
  have hg_int : Integrable g μ := by
    refine ⟨hg_cont.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hg_nn)]
    have hiSup_eq : (fun z ↦ ENNReal.ofReal (g z)) =
        fun z ↦ ⨆ n : ℕ, (Metric.ball o ((n : ℝ) + 1)).indicator
          (fun w ↦ ENNReal.ofReal (g w)) z := by
      funext z
      refine le_antisymm ?_ (iSup_le fun n ↦ indicator_le_self' (fun _ _ ↦ bot_le) z)
      obtain ⟨n, hn⟩ := exists_nat_gt (dist z o)
      refine le_iSup_of_le n ?_
      rw [indicator_of_mem (Metric.mem_ball.mpr (by linarith))]
    have hmono : Monotone fun n : ℕ ↦
        (Metric.ball o ((n : ℝ) + 1)).indicator (fun w ↦ ENNReal.ofReal (g w)) := by
      intro m n hmn z
      exact indicator_le_indicator_of_subset
        (Metric.ball_subset_ball (by exact_mod_cast Nat.add_le_add_right hmn 1))
        (fun _ ↦ bot_le) z
    have hmeas : ∀ n : ℕ, Measurable ((Metric.ball o ((n : ℝ) + 1)).indicator
        (fun w ↦ ENNReal.ofReal (g w))) := fun n ↦
      (ENNReal.continuous_ofReal.comp hg_cont).measurable.indicator
        Metric.isOpen_ball.measurableSet
    rw [hiSup_eq, lintegral_iSup hmeas hmono]
    refine (iSup_le (a := ENNReal.ofReal (400 * C * Mv ^ 2)) fun n : ℕ ↦ ?_).trans_lt
      ENNReal.ofReal_lt_top
    rw [lintegral_indicator Metric.isOpen_ball.measurableSet]
    have hint_n : IntegrableOn g (Metric.ball o ((n : ℝ) + 1)) μ :=
      (hg_cont.continuousOn.integrableOn_compact (isCompact_closedBall o ((n : ℝ) + 1))).mono_set
        Metric.ball_subset_closedBall
    rw [← ofReal_integral_eq_lintegral_ofReal hint_n (Filter.Eventually.of_forall hg_nn)]
    exact ENNReal.ofReal_le_ofReal (setIntegral_ball_norm_sq_mgradient_le
      (by linarith [Nat.cast_nonneg (α := ℝ) n]) hvol hv hv_pos hv_le hv_sub)
  -- Step 2: Weighted annulus bound and dominated convergence as `R → ∞` yield `∫ g = 0`.
  have hint_zero : ∫ z, g z ∂μ = 0 := by
    refine le_antisymm ?_ (integral_nonneg hg_nn)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    set K : ℝ := 100 * C * Mv ^ 2
    have hK_nn : 0 ≤ K := by positivity
    set t : ℝ := (K + 1) / ε
    have ht_pos : 0 < t := by positivity
    have hK_div_t : t⁻¹ * K ≤ ε := by
      rw [inv_eq_one_div, one_div_mul_eq_div, div_le_iff₀ ht_pos]
      have h1 : ε * t = K + 1 := by dsimp only [t]; field_simp [hε.ne']
      linarith
    have htend_ball :
        Tendsto (fun n : ℕ ↦ ∫ z in Metric.ball o ((n : ℝ) + 1), g z ∂μ) atTop
          (𝓝 (∫ z, g z ∂μ)) := by
      have hdom := tendsto_integral_of_dominated_convergence g
        (F := fun n : ℕ ↦ (Metric.ball o ((n : ℝ) + 1)).indicator g)
        (fun n ↦ hg_cont.aestronglyMeasurable.indicator Metric.isOpen_ball.measurableSet)
        hg_int
        (fun n ↦ Filter.Eventually.of_forall fun z ↦ by
          by_cases hz : z ∈ Metric.ball o ((n : ℝ) + 1)
          · simp [indicator_of_mem hz, Real.norm_of_nonneg (hg_nn z)]
          · simp [indicator_of_notMem hz, hg_nn z])
        (Filter.Eventually.of_forall fun z ↦ tendsto_const_nhds.congr' (by
          obtain ⟨N, hN⟩ := exists_nat_gt (dist z o)
          filter_upwards [eventually_ge_atTop N] with n hn
          have hmem : z ∈ Metric.ball o ((n : ℝ) + 1) :=
            Metric.mem_ball.mpr (by
              have hle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
              linarith)
          exact (indicator_of_mem hmem g).symm))
      exact hdom.congr fun n ↦ integral_indicator Metric.isOpen_ball.measurableSet
    have htend_compl :
        Tendsto (fun n : ℕ ↦ ∫ z in (Metric.ball o ((n : ℝ) + 1))ᶜ, g z ∂μ) atTop (𝓝 0) := by
      have hsub_t :
          Tendsto (fun n : ℕ ↦ (∫ z, g z ∂μ) - ∫ z in Metric.ball o ((n : ℝ) + 1), g z ∂μ)
            atTop (𝓝 ((∫ z, g z ∂μ) - ∫ z, g z ∂μ)) :=
        tendsto_const_nhds.sub htend_ball
      rw [sub_self] at hsub_t
      refine hsub_t.congr fun n ↦ ?_
      have hadd := integral_add_compl (s := Metric.ball o ((n : ℝ) + 1))
        Metric.isOpen_ball.measurableSet hg_int
      linarith
    have htend_rhs :
        Tendsto (fun n : ℕ ↦ t * ∫ z in (Metric.ball o ((n : ℝ) + 1))ᶜ, g z ∂μ + t⁻¹ * K)
          atTop (𝓝 (t⁻¹ * K)) := by
      simpa only [mul_zero, zero_add] using
        (htend_compl.const_mul t).add (tendsto_const_nhds (x := t⁻¹ * K))
    have hstep : ∀ n : ℕ,
        ∫ z in Metric.ball o ((n : ℝ) + 1), g z ∂μ ≤
          t * ∫ z in (Metric.ball o ((n : ℝ) + 1))ᶜ, g z ∂μ + t⁻¹ * K := fun n ↦
      setIntegral_ball_le_weighted_compl (by linarith [Nat.cast_nonneg (α := ℝ) n]) ht_pos hvol
        hv hv_pos hv_le hv_sub hg_int
    exact (le_of_tendsto_of_tendsto htend_ball htend_rhs (Filter.Eventually.of_forall hstep)).trans
      hK_div_t
  -- Step 3: Vanishing Dirichlet energy forces `∇v ≡ 0`, so `v` (hence `u`) is constant.
  have hae : g =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hg_nn hg_int).mp hint_zero
  have hgrad0 : ∀ z, TauCeti.Manifold.mgradient I v z = 0 := fun z ↦ by
    have hgz : g z = 0 := congrFun ((hg_cont.ae_eq_iff_eq _ continuous_zero).mp hae) z
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hgz)
  have hv_eq : v x = v y :=
    (hv.mdifferentiable two_ne_zero).apply_eq_of_mfderiv_eq_zero
      (fun z ↦ TauCeti.mvfderiv_eq_zero_iff.mp
        (TauCeti.Manifold.mgradient_eq_zero_iff.mp (hgrad0 z)))
      x y
  exact Real.exp_injective hv_eq

end QuadraticVolumeGrowth

/-! ### 4. Complete Surfaces of Nonnegative Curvature (Ahlfors–Blanc–Fiala–Huber) -/

section NonnegCurvatureSurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] [PreconnectedSpace M]

/-- Every complete preconnected boundaryless smooth Riemannian surface (`dim M = 2`) with
nonnegative Ricci curvature is parabolic. -/
theorem isParabolic_of_complete_surface_nonneg_ricci
    (hdim : Module.finrank ℝ E = 2)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      0 ≤ (CovariantDerivative.leviCivitaConnection I M).ricciTensor x w w) :
    IsParabolic I M := by
  rcases isEmpty_or_nonempty M with _ | ⟨⟨o⟩⟩
  · exact isParabolic_of_subsingleton
  · have _ : ProperSpace M := TauCeti.Manifold.properSpace_of_completeSpace I
    let _ : MeasurableSpace M := borel M
    have _ : BorelSpace M := ⟨rfl⟩
    have _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    refine isParabolic_of_quadratic_volume_growth o (C := unitSphereVolume 2 / 2)
      fun R hR ↦ ?_
    have hR_pos : 0 < R := by linarith
    have hle1 := ballVolumeRatio_le_one (I := I) (M := M) (by omega) hRic o R
    rw [ballVolumeRatio_def, hdim] at hle1
    have hV_pos : 0 < modelBallVolume 2 0 R :=
      modelBallVolume_pos (by omega) hR_pos
    have hle_model := (div_le_one hV_pos).mp hle1
    rwa [modelBallVolume_zero_eq (by omega) hR_pos.le, Nat.cast_ofNat] at hle_model

/-- **Ahlfors–Blanc–Fiala–Huber theorem**: every complete preconnected boundaryless smooth
Riemannian surface (`dim M = 2`) with nonnegative scalar curvature is parabolic. -/
theorem isParabolic_of_complete_surface_nonneg_curvature
    (hdim : Module.finrank ℝ E = 2)
    (hR : ∀ x : M, 0 ≤ (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x) :
    IsParabolic I M := by
  refine isParabolic_of_complete_surface_nonneg_ricci hdim fun x w ↦ ?_
  rw [CovariantDerivative.ricciTensor_eq_half_scalarCurvature_mul_inner_of_finrank_two hdim x w w]
  exact mul_nonneg (div_nonneg (hR x) zero_le_two) real_inner_self_nonneg

/-- Every complete preconnected boundaryless smooth Riemannian surface (`dim M = 2`) with
nonnegative sectional (Gaussian) curvature is parabolic. -/
theorem isParabolic_of_complete_surface_nonneg_sectionalCurvature
    (hdim : Module.finrank ℝ E = 2)
    (hK : ∀ (x : M) (e₁ e₂ : TangentSpace I x), Orthonormal ℝ ![e₁, e₂] →
      0 ≤ (CovariantDerivative.leviCivitaConnection I M).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) x e₁ e₂) :
    IsParabolic I M := by
  refine isParabolic_of_complete_surface_nonneg_curvature hdim fun x ↦ ?_
  have hdimT : Module.finrank ℝ (TangentSpace I x) = 2 := by
    rw [TauCeti.finrank_tangentSpace]; exact hdim
  let b : OrthonormalBasis (Fin 2) ℝ (TangentSpace I x) :=
    (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex (finCongr hdimT)
  have horth : Orthonormal ℝ ![b 0, b 1] := by
    have heq : ![b 0, b 1] = b := by
      ext i; fin_cases i <;> rfl
    rw [heq]
    exact b.orthonormal
  have hsec := hK x (b 0) (b 1) horth
  rw [CovariantDerivative.sectionalCurvature_eq_half_scalarCurvature_of_finrank_two hdim x
    (b 0) (b 1) horth] at hsec
  linarith

end NonnegCurvatureSurface

/-! ### 5. Euclidean Witnesses and Sharpness Counterexample -/

section EuclideanWitnesses

/-- Positive noncompact witness: the Euclidean plane `ℝ²` is parabolic. -/
theorem isParabolic_euclideanSpace_two :
    IsParabolic (𝓡 2) (EuclideanSpace ℝ (Fin 2)) :=
  isParabolic_of_complete_surface_nonneg_curvature
    (by simp) (fun x ↦ by simp)

/-- **Sharpness counterexample**: three-dimensional Euclidean space `ℝ³` is not parabolic,
witnessed by the bounded-above smooth strictly subharmonic function
`u(x) = -(1 + ‖x‖²) ^ (-1/2)`, which satisfies `Δ u(x) = 3 (1 + ‖x‖²) ^ (-5/2) > 0`. -/
theorem not_isParabolic_euclideanSpace_three :
    ¬ IsParabolic (𝓡 3) (EuclideanSpace ℝ (Fin 3)) := by
  let F := EuclideanSpace ℝ (Fin 3)
  let f : F → ℝ := fun x ↦ 1 + ‖x‖ ^ 2
  let h : ℝ → ℝ := fun t ↦ -(t ^ (-(1 / 2 : ℝ)))
  let u : F → ℝ := h ∘ f
  have hf_pos : ∀ x : F, 0 < f x := fun x ↦ by dsimp only [f]; positivity
  have hf_c2 : ContMDiff (𝓡 3) 𝓘(ℝ) 2 f :=
    contMDiff_const.add (contDiff_norm_sq ℝ (E := F) (n := 2)).contMDiff
  have hh_c2 : ContDiffOn ℝ 2 h (Set.Ioi 0) :=
    (contDiffOn_id.rpow_const_of_ne fun t ht ↦ (Set.mem_Ioi.mp ht).ne').neg
  have hu_c2 : ContMDiff (𝓡 3) 𝓘(ℝ) 2 u := fun x ↦
    (hh_c2.contDiffAt (isOpen_Ioi.mem_nhds (hf_pos x))).contMDiffAt.comp x (hf_c2 x)
  have hh_d1 : ∀ t : ℝ, 0 < t → deriv h t = (1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)) := fun t ht ↦ by
    have hd : HasDerivAt h ((1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ))) t := by
      refine (((hasDerivAt_id t).rpow_const (p := -(1 / 2 : ℝ)) (Or.inl ht.ne')).neg).congr_deriv ?_
      norm_num
    exact hd.deriv
  have hh_d2 : ∀ t : ℝ, 0 < t → deriv (deriv h) t = -(3 / 4 : ℝ) * t ^ (-(5 / 2 : ℝ)) := by
    intro t ht
    have hev : deriv h =ᶠ[𝓝 t] fun s ↦ (1 / 2 : ℝ) * s ^ (-(3 / 2 : ℝ)) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) hh_d1
    rw [hev.deriv_eq]
    have hd : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ (-(3 / 2 : ℝ)))
        (-(3 / 4 : ℝ) * t ^ (-(5 / 2 : ℝ))) t := by
      refine (((hasDerivAt_id t).rpow_const (p := -(3 / 2 : ℝ))
        (Or.inl ht.ne')).const_mul (1 / 2 : ℝ)).congr_deriv ?_
      norm_num
      ring
    exact hd.deriv
  have hΔf : ∀ x : F, TauCeti.Manifold.laplaceBeltrami (𝓡 3) f x = 6 := fun x ↦ by
    have hadd : f = (fun _ : F ↦ (1 : ℝ)) + fun y : F ↦ ‖y‖ ^ 2 := rfl
    rw [hadd, TauCeti.Manifold.laplaceBeltrami_add (𝓡 3) contMDiff_const
      (contDiff_norm_sq ℝ (E := F) (n := 2)).contMDiff x,
      TauCeti.Manifold.laplaceBeltrami_const, zero_add,
      TauCeti.Manifold.laplaceBeltrami_norm_sq, finrank_euclideanSpace_fin]
    norm_num
  have hgradf : ∀ x : F, ‖TauCeti.Manifold.mgradient (𝓡 3) f x‖ ^ 2 = 4 * ‖x‖ ^ 2 := fun x ↦ by
    have hadd : f = (fun _ : F ↦ (1 : ℝ)) + fun y : F ↦ ‖y‖ ^ 2 := rfl
    have h1 : MDifferentiable (𝓡 3) 𝓘(ℝ) (fun _ : F ↦ (1 : ℝ)) :=
      (contMDiff_const (n := 2)).mdifferentiable two_ne_zero
    have h2 : MDifferentiable (𝓡 3) 𝓘(ℝ) (fun y : F ↦ ‖y‖ ^ 2) :=
      ((contDiff_norm_sq ℝ (E := F) (n := 2)).contMDiff).mdifferentiable two_ne_zero
    have hg : TauCeti.Manifold.mgradient (𝓡 3) f x =
        TauCeti.Manifold.mgradient (𝓡 3) (fun y : F ↦ ‖y‖ ^ 2) x := by
      rw [hadd, congrFun (TauCeti.Manifold.mgradient_add h1 h2) x,
        TauCeti.Manifold.mgradient_const, zero_add]
    rw [hg, TauCeti.Manifold.norm_mgradient_norm_sq_model_space (F := F) x]
    ring
  have hu_sub : ∀ x : F, 0 ≤ TauCeti.Manifold.laplaceBeltrami (𝓡 3) u x := fun x ↦ by
    rw [TauCeti.Manifold.laplaceBeltrami_comp (𝓡 3) isOpen_Ioi hh_c2 hf_c2
      (fun y ↦ Set.mem_Ioi.mpr (hf_pos y)) x,
      hh_d1 (f x) (hf_pos x), hh_d2 (f x) (hf_pos x), hΔf x, hgradf x]
    have hpow : (f x) ^ (-(3 / 2 : ℝ)) = f x * (f x) ^ (-(5 / 2 : ℝ)) := by
      conv_lhs => rw [show -(3 / 2 : ℝ) = 1 + -(5 / 2 : ℝ) by norm_num]
      rw [Real.rpow_add (hf_pos x), Real.rpow_one]
    rw [hpow]
    have hsimp :
        (1 / 2 : ℝ) * (f x * f x ^ (-(5 / 2 : ℝ))) * 6 +
          -(3 / 4 : ℝ) * f x ^ (-(5 / 2 : ℝ)) * (4 * ‖x‖ ^ 2) =
        3 * f x ^ (-(5 / 2 : ℝ)) := by
      dsimp only [f]; ring
    rw [hsimp]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg (hf_pos x).le _)
  have hu_bdd : BddAbove (Set.range u) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact neg_nonpos.mpr (Real.rpow_nonneg (hf_pos x).le _)
  intro hP
  let e₀ : F := EuclideanSpace.basisFun (Fin 3) ℝ 0
  have heq : u 0 = u e₀ := hP.eq_const_of_subharmonic hu_c2 hu_sub hu_bdd 0 e₀
  have hu0 : u 0 = -1 := by simp [u, h, f]
  have he0_norm : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 0
  have hue0 : u e₀ = -((2 : ℝ) ^ (-(1 / 2 : ℝ))) := by
    simp only [u, h, f, Function.comp_apply, he0_norm, one_pow]
    norm_num
  rw [hu0, hue0] at heq
  have h2pow : (2 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by linarith
  have hsq : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (1 : ℝ) ^ 2 := congrArg (· ^ 2) h2pow
  rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two] at hsq
  norm_num at hsq

end EuclideanWitnesses

end RiemannianGeometry

end
