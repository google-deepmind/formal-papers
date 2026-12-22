/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.Riemannian.ClosedBallMetric
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import TauCeti.Geometry.Manifold.Morse.Index
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Bilinear
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Morse Spacetimes: Boundary-Free Morse Functions, Lorentzian Cone Structure, and Quadratic Models

This module lays the algebraic and differential-geometric foundations of Morse spacetimes on
smooth Riemannian manifolds (possibly with boundary):

* **Boundary-free Morse functions and coindex**: `Lorentzian.IsBoundaryFreeMorse` records
  smoothness, interiority of all critical points (tested via `mvfderiv I f x = 0` so chart
  inverses are never differentiated at boundary points), and nondegeneracy at every critical
  point; `Lorentzian.morseCoindex` is the Morse index of `-f`, satisfying
  `manifoldMorseIndex + morseCoindex = finrank ℝ E` at nondegenerate critical points.
* **Morse--Lorentzian bilinear form and pointwise causal cones**:
  `Lorentzian.morseLorentzianBilin` defines `g_x = ‖∇f_x‖² ⟪·, ·⟫ - ζ df_x ⊗ df_x`, together
  with `IsMorseTimelikeVector`, `IsMorseFutureTimelikeVector`, `IsMorsePastTimelikeVector`, scaling
  and negation invariances, and the opening-angle characterizations (`lem:zetatheta`, including the
  `ζ = 2`, `θ = π / 4` case).
* **Regular-locus Lorentzian metric**: on the open submanifold
  `Lorentzian.MorseRegularLocus`, `morseRegLorentzMetric` is a smooth nondegenerate Lorentzian
  metric of signature `(finrank ℝ E - 1, 1)` with canonical time orientation
  `morseTimeOrientation` given by `mgradient`.
* **Quadratic Morse models**: `quadraticMorseFun` on `EuclideanSpace ℝ (Fin d)` and
  `flatClosedBallQuadraticMorseFun` on the compact manifold with boundary `FlatClosedBall n`, with
  exact gradient, boundary-free Morse, index, and coindex computations.

## Main declarations

* `Lorentzian.IsBoundaryFreeMorse`, `Lorentzian.morseCoindex`
* `Lorentzian.morseLorentzianBilin`, `Lorentzian.IsMorseTimelikeVector`,
  `Lorentzian.IsMorseFutureTimelikeVector`, `Lorentzian.IsMorsePastTimelikeVector`
* `Lorentzian.morseLorentzianBilin_eq_zero_iff`,
  `Lorentzian.isMorseTimelikeVector_iff_inner_sq_gt`,
  `Lorentzian.isMorseFutureTimelikeVector_iff_angle`,
  `Lorentzian.isMorseTimelikeVector_zeta_two_iff_angle`,
  `Lorentzian.isMorseFutureTimelikeVector_zeta_two_iff_angle`
* `Lorentzian.MorseRegularLocus`, `Lorentzian.morseRegLorentzMetric`,
  `Lorentzian.isLorentzianMetric_morseRegLorentzMetric`, `Lorentzian.morseTimeOrientation`,
  `Lorentzian.isFutureTimelikeVector_morseTimeOrientation_iff`
* `Lorentzian.quadraticMorseFun`, `Lorentzian.gradient_quadraticMorseFun`,
  `Lorentzian.isBoundaryFreeMorse_quadraticMorseFun`,
  `Lorentzian.manifoldMorseIndex_quadraticMorseFun_zero`,
  `Lorentzian.morseCoindex_quadraticMorseFun_zero`
* `Lorentzian.flatClosedBallQuadraticMorseFun`,
  `Lorentzian.isBoundaryFreeMorse_flatClosedBallQuadraticMorseFun`,
  `Lorentzian.manifoldMorseIndex_flatClosedBallQuadraticMorseFun_zero`,
  `Lorentzian.morseCoindex_flatClosedBallQuadraticMorseFun_zero`

## References

* Lucas Dahinden, Liang Jin, *On the causal discontinuity of Morse spacetimes*, arXiv:2402.16571
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter Manifold Metric Module Set TopologicalSpace
open scoped ContDiff Manifold RealInnerProductSpace Topology

/-! ### 1. Boundary-Free Morse Functions and Coindex -/

namespace Lorentzian

open TauCeti TauCeti.Manifold

section BoundaryFreeMorse

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]

/-- A real-valued function `f` on a smooth manifold (possibly with boundary) is **boundary-free
Morse** if it is smooth (`C^∞`), all critical points (tested via `mvfderiv I f x = 0`) lie in the
manifold interior, and every critical point is nondegenerate in the preferred chart. -/
def IsBoundaryFreeMorse (f : M → ℝ) : Prop :=
  ContMDiff I 𝓘(ℝ) ∞ f ∧
    (∀ x : M, mvfderiv I f x = 0 → I.IsInteriorPoint x) ∧
    (∀ x : M, mvfderiv I f x = 0 → IsManifoldNondegenerateCriticalPoint I f x)

variable {I} {f : M → ℝ}

theorem isBoundaryFreeMorse_def :
    IsBoundaryFreeMorse I f ↔
      ContMDiff I 𝓘(ℝ) ∞ f ∧
        (∀ x : M, mvfderiv I f x = 0 → I.IsInteriorPoint x) ∧
        (∀ x : M, mvfderiv I f x = 0 → IsManifoldNondegenerateCriticalPoint I f x) := by
  rw [IsBoundaryFreeMorse]

@[simp, grind =]
theorem isBoundaryFreeMorse_iff :
    IsBoundaryFreeMorse I f ↔
      ContMDiff I 𝓘(ℝ) ∞ f ∧
        (∀ x : M, mvfderiv I f x = 0 → I.IsInteriorPoint x) ∧
        (∀ x : M, mvfderiv I f x = 0 → IsManifoldNondegenerateCriticalPoint I f x) := by
  rw [IsBoundaryFreeMorse]

theorem IsBoundaryFreeMorse.contMDiff (hf : IsBoundaryFreeMorse I f) : ContMDiff I 𝓘(ℝ) ∞ f :=
  hf.1

theorem IsBoundaryFreeMorse.isInteriorPoint (hf : IsBoundaryFreeMorse I f) {x : M}
    (hx : mvfderiv I f x = 0) : I.IsInteriorPoint x :=
  hf.2.1 x hx

theorem IsBoundaryFreeMorse.isManifoldNondegenerateCriticalPoint
    (hf : IsBoundaryFreeMorse I f) {x : M} (hx : mvfderiv I f x = 0) :
    IsManifoldNondegenerateCriticalPoint I f x :=
  hf.2.2 x hx

theorem IsBoundaryFreeMorse.neg (hf : IsBoundaryFreeMorse I f) :
    IsBoundaryFreeMorse I (-f) := by
  refine ⟨hf.contMDiff.neg, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [mvfderiv_neg, neg_eq_zero] at hx
    exact hf.isInteriorPoint hx
  · rw [mvfderiv_neg, neg_eq_zero] at hx
    exact (hf.isManifoldNondegenerateCriticalPoint hx).neg

theorem isBoundaryFreeMorse_neg_iff :
    IsBoundaryFreeMorse I (-f) ↔ IsBoundaryFreeMorse I f :=
  ⟨fun h ↦ by simpa using h.neg, IsBoundaryFreeMorse.neg⟩

private theorem isNondegenerateCriticalPoint_const_smul {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {g : V → ℝ} {y : V} (hg : IsNondegenerateCriticalPoint g y)
    {c : ℝ} (hc : c ≠ 0) : IsNondegenerateCriticalPoint (c • g) y := by
  have h1 : fderiv ℝ (c • g) = fun z ↦ c • fderiv ℝ g z := by
    funext z
    by_cases hz : DifferentiableAt ℝ g z
    · exact (hz.hasFDerivAt.const_smul c).fderiv
    · have hcz : ¬ DifferentiableAt ℝ (c • g) z := fun h ↦
        hz (by simpa [smul_smul, inv_mul_cancel₀ hc] using h.const_smul c⁻¹)
      rw [fderiv_zero_of_not_differentiableAt hz, fderiv_zero_of_not_differentiableAt hcz,
        smul_zero]
  have h2 : fderiv ℝ (fderiv ℝ (c • g)) y = c • fderiv ℝ (fderiv ℝ g) y := by
    rw [h1]
    have hdiff : DifferentiableAt ℝ (fderiv ℝ g) y :=
      (hg.contDiffAt.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    exact (hdiff.hasFDerivAt.const_smul c).fderiv
  refine ⟨hg.contDiffAt.const_smul c, ?_, ?_⟩
  · rw [h1]; simp only [hg.fderiv_eq_zero, smul_zero]
  · rw [h2]
    obtain ⟨e, he⟩ := hg.isInvertible
    refine ContinuousLinearMap.IsInvertible.of_inverse
      (g := c⁻¹ • (e.symm : (V →L[ℝ] ℝ) →L[ℝ] V)) ?_ ?_
    · ext v w
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, ← he]
      change c * e (c⁻¹ • e.symm v) w = v w
      rw [map_smul, smul_apply, smul_eq_mul, ContinuousLinearEquiv.apply_symm_apply,
        ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    · ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, ← he]
      change c⁻¹ • e.symm (c • e v) = v
      rw [map_smul, ContinuousLinearEquiv.symm_apply_apply, smul_smul, inv_mul_cancel₀ hc,
        one_smul]

theorem IsBoundaryFreeMorse.const_smul (hf : IsBoundaryFreeMorse I f) {c : ℝ} (hc : c ≠ 0) :
    IsBoundaryFreeMorse I (c • f) := by
  refine ⟨(contMDiff_const (I := I) (I' := 𝓘(ℝ)) (c := c)).mul hf.contMDiff,
    fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [mvfderiv_const_smul_field, smul_eq_zero, or_iff_right hc] at hx
    exact hf.isInteriorPoint hx
  · rw [mvfderiv_const_smul_field, smul_eq_zero, or_iff_right hc] at hx
    have hnd := (isManifoldNondegenerateCriticalPoint_iff I).1
      (hf.isManifoldNondegenerateCriticalPoint hx)
    rw [isManifoldNondegenerateCriticalPoint_iff]
    exact isNondegenerateCriticalPoint_const_smul hnd hc

/-- On a boundaryless smooth manifold, `IsBoundaryFreeMorse` coincides with `IsMorse`. -/
theorem isBoundaryFreeMorse_iff_isMorse [I.Boundaryless] :
    IsBoundaryFreeMorse I f ↔ IsMorse I f := by
  rw [isBoundaryFreeMorse_iff, isMorse_iff]
  constructor
  · rintro ⟨hsm, -, hnd⟩
    refine ⟨hsm, fun x hx ↦ hnd x ?_⟩
    rw [← mem_criticalPoints, mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero]
    exact hx
  · rintro ⟨hsm, hnd⟩
    refine ⟨hsm, fun _ _ ↦ BoundarylessManifold.isInteriorPoint, fun x hx ↦ hnd x ?_⟩
    rw [← mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero, mem_criticalPoints]
    exact hx

end BoundaryFreeMorse

section Coindex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]

/-- The **Morse coindex** of `f : M → ℝ` at `x`, defined as the manifold Morse index of `-f` at
`x`. At a nondegenerate critical point in finite dimensions this is the positive index of inertia
of the Hessian. -/
def morseCoindex (f : M → ℝ) (x : M) : ℕ :=
  manifoldMorseIndex I (-f) x

variable {I} {f : M → ℝ} {x : M}

theorem morseCoindex_def : morseCoindex I f x = manifoldMorseIndex I (-f) x := by
  rw [morseCoindex]

theorem manifoldMorseIndex_add_morseCoindex (h : IsManifoldNondegenerateCriticalPoint I f x) :
    manifoldMorseIndex I f x + morseCoindex I f x = Module.finrank ℝ E := by
  rw [morseCoindex_def, add_comm]
  exact h.manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank

@[simp]
theorem morseCoindex_neg : morseCoindex I (-f) x = manifoldMorseIndex I f x := by
  rw [morseCoindex_def, neg_neg]

theorem morseCoindex_le_finrank : morseCoindex I f x ≤ Module.finrank ℝ E := by
  rw [morseCoindex_def]
  exact manifoldMorseIndex_le_finrank

end Coindex

/-! ### 2. Morse--Lorentzian Bilinear Form and Pointwise Causal Cones -/

section BilinearForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The **Morse--Lorentzian symmetric bilinear form** associated to a function `f : M → ℝ` and
steepness parameter `ζ : ℝ` at `x ∈ M`:
`g_x(v, w) = ‖∇f(x)‖² ⟪v, w⟫ - ζ df_x(v) df_x(w)`. -/
def morseLorentzianBilin (f : M → ℝ) (ζ : ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  ‖mgradient I f x‖ ^ 2 • (RiemannianBundle.g (E := fun y : M ↦ TangentSpace I y)).inner x -
    ζ • ((mvfderiv I f x).smulRight (mvfderiv I f x))

variable {I}

@[simp]
theorem morseLorentzianBilin_apply (f : M → ℝ) (ζ : ℝ) (x : M) (v w : TangentSpace I x) :
    morseLorentzianBilin I f ζ x v w =
      ‖mgradient I f x‖ ^ 2 * inner ℝ v w - ζ * mvfderiv I f x v * mvfderiv I f x w := by
  rw [morseLorentzianBilin]
  simp only [sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  change ‖mgradient I f x‖ ^ 2 * inner ℝ v w - ζ * (mvfderiv I f x v * mvfderiv I f x w) = _
  ring

theorem morseLorentzianBilin_apply_eq_inner (f : M → ℝ) (ζ : ℝ) (x : M)
    (v w : TangentSpace I x) :
    morseLorentzianBilin I f ζ x v w =
      ‖mgradient I f x‖ ^ 2 * inner ℝ v w -
        ζ * inner ℝ (mgradient I f x) v * inner ℝ (mgradient I f x) w := by
  rw [morseLorentzianBilin_apply, inner_mgradient, inner_mgradient]

theorem morseLorentzianBilin_comm (f : M → ℝ) (ζ : ℝ) (x : M) (v w : TangentSpace I x) :
    morseLorentzianBilin I f ζ x v w = morseLorentzianBilin I f ζ x w v := by
  simp only [morseLorentzianBilin_apply, real_inner_comm]
  ring

theorem isSymm_morseLorentzianBilin (f : M → ℝ) (ζ : ℝ) (x : M) :
    (morseLorentzianBilin I f ζ x).toBilinForm.IsSymm :=
  ⟨fun v w ↦ morseLorentzianBilin_comm f ζ x v w⟩

theorem morseLorentzianBilin_const_mul (f : M → ℝ) (c ζ : ℝ) (x : M) :
    morseLorentzianBilin I (fun y ↦ c * f y) ζ x = c ^ 2 • morseLorentzianBilin I f ζ x := by
  ext v w
  have hm : mgradient I (fun y ↦ c * f y) x = c • mgradient I f x :=
    congrFun (mgradient_smul (I := I) (f := f) c) x
  have hd : mvfderiv I (fun y ↦ c * f y) x = c • mvfderiv I f x :=
    mvfderiv_const_smul_field f x c
  simp only [morseLorentzianBilin_apply, hm, hd, smul_apply, smul_eq_mul,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

@[simp]
theorem morseLorentzianBilin_neg (f : M → ℝ) (ζ : ℝ) (x : M) :
    morseLorentzianBilin I (-f) ζ x = morseLorentzianBilin I f ζ x := by
  ext v w
  simp only [morseLorentzianBilin_apply, mgradient_neg, norm_neg, mvfderiv_neg,
    neg_apply, mul_neg, neg_mul, neg_neg]

theorem morseLorentzianBilin_eq_zero_of_mvfderiv_eq_zero {f : M → ℝ} {x : M} (ζ : ℝ)
    (hx : mvfderiv I f x = 0) : morseLorentzianBilin I f ζ x = 0 := by
  ext v w
  have hm : mgradient I f x = 0 := mgradient_eq_zero_iff.2 hx
  simp [hm, hx]

theorem morseLorentzianBilin_apply_mgradient_left (f : M → ℝ) (ζ : ℝ) (x : M)
    (v : TangentSpace I x) :
    morseLorentzianBilin I f ζ x (mgradient I f x) v =
      (1 - ζ) * ‖mgradient I f x‖ ^ 2 * mvfderiv I f x v := by
  rw [morseLorentzianBilin_apply, inner_mgradient, mvfderiv_apply_mgradient,
    real_inner_self_eq_norm_sq]
  ring

theorem morseLorentzianBilin_apply_mgradient_self (f : M → ℝ) (ζ : ℝ) (x : M) :
    morseLorentzianBilin I f ζ x (mgradient I f x) (mgradient I f x) =
      (1 - ζ) * ‖mgradient I f x‖ ^ 4 := by
  rw [morseLorentzianBilin_apply_mgradient_left, mvfderiv_apply_mgradient,
    real_inner_self_eq_norm_sq]
  ring

end BilinearForm

section PointwiseCausal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- A tangent vector `v` at `x` is **Morse timelike** for `(f, ζ)` if
`morseLorentzianBilin I f ζ x v v < 0`. -/
def IsMorseTimelikeVector (f : M → ℝ) (ζ : ℝ) (x : M) (v : TangentSpace I x) : Prop :=
  morseLorentzianBilin I f ζ x v v < 0

/-- A tangent vector `v` at `x` is **Morse future-timelike** for `(f, ζ)` if it is Morse
timelike and satisfies `0 < mvfderiv I f x v`. -/
def IsMorseFutureTimelikeVector (f : M → ℝ) (ζ : ℝ) (x : M) (v : TangentSpace I x) : Prop :=
  morseLorentzianBilin I f ζ x v v < 0 ∧ 0 < mvfderiv I f x v

/-- A tangent vector `v` at `x` is **Morse past-timelike** for `(f, ζ)` if it is Morse
timelike and satisfies `mvfderiv I f x v < 0`. -/
def IsMorsePastTimelikeVector (f : M → ℝ) (ζ : ℝ) (x : M) (v : TangentSpace I x) : Prop :=
  morseLorentzianBilin I f ζ x v v < 0 ∧ mvfderiv I f x v < 0

variable {I}

theorem isMorseTimelikeVector_def (f : M → ℝ) (ζ : ℝ) (x : M) (v : TangentSpace I x) :
    IsMorseTimelikeVector I f ζ x v ↔ morseLorentzianBilin I f ζ x v v < 0 := by
  rw [IsMorseTimelikeVector]

theorem isMorseFutureTimelikeVector_def (f : M → ℝ) (ζ : ℝ) (x : M) (v : TangentSpace I x) :
    IsMorseFutureTimelikeVector I f ζ x v ↔
      morseLorentzianBilin I f ζ x v v < 0 ∧ 0 < mvfderiv I f x v := by
  rw [IsMorseFutureTimelikeVector]

theorem isMorsePastTimelikeVector_def (f : M → ℝ) (ζ : ℝ) (x : M) (v : TangentSpace I x) :
    IsMorsePastTimelikeVector I f ζ x v ↔
      morseLorentzianBilin I f ζ x v v < 0 ∧ mvfderiv I f x v < 0 := by
  rw [IsMorsePastTimelikeVector]

@[simp, grind =]
theorem isMorseTimelikeVector_iff (f : M → ℝ) (ζ : ℝ) (x : M) (v : TangentSpace I x) :
    IsMorseTimelikeVector I f ζ x v ↔ morseLorentzianBilin I f ζ x v v < 0 := by
  rw [IsMorseTimelikeVector]

@[simp, grind =]
theorem isMorseFutureTimelikeVector_iff (f : M → ℝ) (ζ : ℝ) (x : M) (v : TangentSpace I x) :
    IsMorseFutureTimelikeVector I f ζ x v ↔
      morseLorentzianBilin I f ζ x v v < 0 ∧ 0 < mvfderiv I f x v := by
  rw [IsMorseFutureTimelikeVector]

@[simp, grind =]
theorem isMorsePastTimelikeVector_iff (f : M → ℝ) (ζ : ℝ) (x : M) (v : TangentSpace I x) :
    IsMorsePastTimelikeVector I f ζ x v ↔
      morseLorentzianBilin I f ζ x v v < 0 ∧ mvfderiv I f x v < 0 := by
  rw [IsMorsePastTimelikeVector]

theorem IsMorseTimelikeVector.ne_zero {f : M → ℝ} {ζ : ℝ} {x : M} {v : TangentSpace I x}
    (hv : IsMorseTimelikeVector I f ζ x v) : v ≠ 0 := by
  rintro rfl
  simp only [isMorseTimelikeVector_iff, map_zero, lt_self_iff_false] at hv

theorem IsMorseTimelikeVector.mvfderiv_ne_zero {f : M → ℝ} {ζ : ℝ} {x : M}
    {v : TangentSpace I x} (hv : IsMorseTimelikeVector I f ζ x v) : mvfderiv I f x ≠ 0 := by
  intro hx
  have hb := morseLorentzianBilin_eq_zero_of_mvfderiv_eq_zero ζ hx
  rw [isMorseTimelikeVector_iff, hb] at hv
  simp at hv

theorem IsMorseTimelikeVector.mgradient_ne_zero {f : M → ℝ} {ζ : ℝ} {x : M}
    {v : TangentSpace I x} (hv : IsMorseTimelikeVector I f ζ x v) : mgradient I f x ≠ 0 :=
  mt mgradient_eq_zero_iff.1 hv.mvfderiv_ne_zero

theorem IsMorseFutureTimelikeVector.isMorseTimelikeVector {f : M → ℝ} {ζ : ℝ} {x : M}
    {v : TangentSpace I x} (hv : IsMorseFutureTimelikeVector I f ζ x v) :
    IsMorseTimelikeVector I f ζ x v := by
  rw [isMorseTimelikeVector_iff]
  exact (isMorseFutureTimelikeVector_iff f ζ x v).1 hv |>.1

theorem IsMorseFutureTimelikeVector.ne_zero {f : M → ℝ} {ζ : ℝ} {x : M}
    {v : TangentSpace I x} (hv : IsMorseFutureTimelikeVector I f ζ x v) : v ≠ 0 :=
  hv.isMorseTimelikeVector.ne_zero

theorem IsMorseFutureTimelikeVector.mvfderiv_ne_zero {f : M → ℝ} {ζ : ℝ} {x : M}
    {v : TangentSpace I x} (hv : IsMorseFutureTimelikeVector I f ζ x v) : mvfderiv I f x ≠ 0 :=
  hv.isMorseTimelikeVector.mvfderiv_ne_zero

theorem IsMorseFutureTimelikeVector.mgradient_ne_zero {f : M → ℝ} {ζ : ℝ} {x : M}
    {v : TangentSpace I x} (hv : IsMorseFutureTimelikeVector I f ζ x v) : mgradient I f x ≠ 0 :=
  hv.isMorseTimelikeVector.mgradient_ne_zero

theorem IsMorsePastTimelikeVector.isMorseTimelikeVector {f : M → ℝ} {ζ : ℝ} {x : M}
    {v : TangentSpace I x} (hv : IsMorsePastTimelikeVector I f ζ x v) :
    IsMorseTimelikeVector I f ζ x v := by
  rw [isMorseTimelikeVector_iff]
  exact (isMorsePastTimelikeVector_iff f ζ x v).1 hv |>.1

theorem IsMorsePastTimelikeVector.ne_zero {f : M → ℝ} {ζ : ℝ} {x : M} {v : TangentSpace I x}
    (hv : IsMorsePastTimelikeVector I f ζ x v) : v ≠ 0 :=
  hv.isMorseTimelikeVector.ne_zero

theorem IsMorsePastTimelikeVector.mvfderiv_ne_zero {f : M → ℝ} {ζ : ℝ} {x : M}
    {v : TangentSpace I x} (hv : IsMorsePastTimelikeVector I f ζ x v) : mvfderiv I f x ≠ 0 :=
  hv.isMorseTimelikeVector.mvfderiv_ne_zero

theorem IsMorsePastTimelikeVector.mgradient_ne_zero {f : M → ℝ} {ζ : ℝ} {x : M}
    {v : TangentSpace I x} (hv : IsMorsePastTimelikeVector I f ζ x v) : mgradient I f x ≠ 0 :=
  hv.isMorseTimelikeVector.mgradient_ne_zero

theorem isMorseTimelikeVector_smul_iff {f : M → ℝ} {ζ c : ℝ} (hc : c ≠ 0) {x : M}
    (v : TangentSpace I x) :
    IsMorseTimelikeVector I f ζ x (c • v) ↔ IsMorseTimelikeVector I f ζ x v := by
  have hc2 : 0 < c * c := mul_self_pos.mpr hc
  simp only [isMorseTimelikeVector_iff, map_smul, smul_apply, smul_eq_mul, ← mul_assoc]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hc2 h⟩

theorem IsMorseTimelikeVector.smul {f : M → ℝ} {ζ c : ℝ} (hc : c ≠ 0) {x : M}
    {v : TangentSpace I x} (hv : IsMorseTimelikeVector I f ζ x v) :
    IsMorseTimelikeVector I f ζ x (c • v) :=
  (isMorseTimelikeVector_smul_iff hc v).2 hv

theorem isMorseTimelikeVector_neg_iff (f : M → ℝ) (ζ : ℝ) (x : M) (v : TangentSpace I x) :
    IsMorseTimelikeVector I f ζ x (-v) ↔ IsMorseTimelikeVector I f ζ x v := by
  simp

theorem IsMorseFutureTimelikeVector.smul {f : M → ℝ} {ζ c : ℝ} (hc : 0 < c) {x : M}
    {v : TangentSpace I x} (hv : IsMorseFutureTimelikeVector I f ζ x v) :
    IsMorseFutureTimelikeVector I f ζ x (c • v) := by
  refine ⟨hv.isMorseTimelikeVector.smul hc.ne', ?_⟩
  rw [map_smul, smul_eq_mul]
  exact mul_pos hc hv.2

theorem IsMorseFutureTimelikeVector.smul_neg {f : M → ℝ} {ζ c : ℝ} (hc : c < 0) {x : M}
    {v : TangentSpace I x} (hv : IsMorseFutureTimelikeVector I f ζ x v) :
    IsMorsePastTimelikeVector I f ζ x (c • v) := by
  refine ⟨hv.isMorseTimelikeVector.smul hc.ne, ?_⟩
  rw [map_smul, smul_eq_mul]
  exact mul_neg_of_neg_of_pos hc hv.2

theorem IsMorsePastTimelikeVector.smul {f : M → ℝ} {ζ c : ℝ} (hc : 0 < c) {x : M}
    {v : TangentSpace I x} (hv : IsMorsePastTimelikeVector I f ζ x v) :
    IsMorsePastTimelikeVector I f ζ x (c • v) := by
  refine ⟨hv.isMorseTimelikeVector.smul hc.ne', ?_⟩
  rw [map_smul, smul_eq_mul]
  exact mul_neg_of_pos_of_neg hc hv.2

theorem IsMorsePastTimelikeVector.smul_neg {f : M → ℝ} {ζ c : ℝ} (hc : c < 0) {x : M}
    {v : TangentSpace I x} (hv : IsMorsePastTimelikeVector I f ζ x v) :
    IsMorseFutureTimelikeVector I f ζ x (c • v) := by
  refine ⟨hv.isMorseTimelikeVector.smul hc.ne, ?_⟩
  rw [map_smul, smul_eq_mul]
  exact mul_pos_of_neg_of_neg hc hv.2

theorem isMorsePastTimelikeVector_iff_neg (f : M → ℝ) (ζ : ℝ) (x : M) (v : TangentSpace I x) :
    IsMorsePastTimelikeVector I f ζ x v ↔ IsMorseFutureTimelikeVector I f ζ x (-v) := by
  simp only [isMorsePastTimelikeVector_iff, isMorseFutureTimelikeVector_iff, map_neg, neg_pos,
    neg_apply, neg_neg]

theorem IsMorseFutureTimelikeVector.not_neg {f : M → ℝ} {ζ : ℝ} {x : M}
    {v : TangentSpace I x} (hv : IsMorseFutureTimelikeVector I f ζ x v) :
    ¬ IsMorseFutureTimelikeVector I f ζ x (-v) := by
  intro hneg
  have h1 := (isMorseFutureTimelikeVector_iff f ζ x v).1 hv |>.2
  have h2 := (isMorseFutureTimelikeVector_iff f ζ x (-v)).1 hneg |>.2
  rw [map_neg] at h2
  linarith

theorem IsMorsePastTimelikeVector.not_neg {f : M → ℝ} {ζ : ℝ} {x : M}
    {v : TangentSpace I x} (hv : IsMorsePastTimelikeVector I f ζ x v) :
    ¬ IsMorsePastTimelikeVector I f ζ x (-v) := by
  intro hneg
  have h1 := (isMorsePastTimelikeVector_iff f ζ x v).1 hv |>.2
  have h2 := (isMorsePastTimelikeVector_iff f ζ x (-v)).1 hneg |>.2
  rw [map_neg] at h2
  linarith

theorem isMorseFutureTimelikeVector_pos_smul_iff {f : M → ℝ} {ζ c : ℝ} (hc : 0 < c) {x : M}
    (v : TangentSpace I x) :
    IsMorseFutureTimelikeVector I (c • f) ζ x v ↔ IsMorseFutureTimelikeVector I f ζ x v := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  have hbil : morseLorentzianBilin I (c • f) ζ x v v =
      c ^ 2 * morseLorentzianBilin I f ζ x v v := by
    have h := morseLorentzianBilin_const_mul (I := I) f c ζ x
    exact congrArg (fun B : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦ B v v) h
  simp only [isMorseFutureTimelikeVector_iff, hbil, mvfderiv_const_smul_field,
    smul_apply, smul_eq_mul]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨neg_of_mul_neg_right h1 hc2.le, pos_of_mul_pos_right h2 hc.le⟩
  · rintro ⟨h1, h2⟩
    exact ⟨mul_neg_of_pos_of_neg hc2 h1, mul_pos hc h2⟩

theorem isMorseFutureTimelikeVector_const_sq_smul_iff {f : M → ℝ} {ζ c : ℝ} (hc : c ≠ 0)
    {x : M} (v : TangentSpace I x) :
    IsMorseFutureTimelikeVector I (c ^ 2 • f) ζ x v ↔ IsMorseFutureTimelikeVector I f ζ x v :=
  isMorseFutureTimelikeVector_pos_smul_iff (sq_pos_of_ne_zero hc) v

theorem isMorseFutureTimelikeVector_neg_smul_iff {f : M → ℝ} {ζ c : ℝ} (hc : c < 0) {x : M}
    (v : TangentSpace I x) :
    IsMorseFutureTimelikeVector I (c • f) ζ x v ↔ IsMorsePastTimelikeVector I f ζ x v := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc.ne
  have hbil : morseLorentzianBilin I (c • f) ζ x v v =
      c ^ 2 * morseLorentzianBilin I f ζ x v v := by
    have h := morseLorentzianBilin_const_mul (I := I) f c ζ x
    exact congrArg (fun B : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦ B v v) h
  simp only [isMorseFutureTimelikeVector_iff, isMorsePastTimelikeVector_iff, hbil,
    mvfderiv_const_smul_field, smul_apply, smul_eq_mul]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨neg_of_mul_neg_right h1 hc2.le, neg_of_mul_pos_right h2 hc.le⟩
  · rintro ⟨h1, h2⟩
    exact ⟨mul_neg_of_pos_of_neg hc2 h1, mul_pos_of_neg_of_neg hc h2⟩

theorem isMorseFutureTimelikeVector_neg_iff (f : M → ℝ) (ζ : ℝ) (x : M)
    (v : TangentSpace I x) :
    IsMorseFutureTimelikeVector I (-f) ζ x v ↔ IsMorsePastTimelikeVector I f ζ x v := by
  have hneg : (-f : M → ℝ) = (-1 : ℝ) • f := by funext y; simp
  rw [hneg]
  exact isMorseFutureTimelikeVector_neg_smul_iff (by norm_num) v

theorem isMorseFutureTimelikeVector_mgradient {f : M → ℝ} {ζ : ℝ} (hζ : 1 < ζ) {x : M}
    (hx : mvfderiv I f x ≠ 0) :
    IsMorseFutureTimelikeVector I f ζ x (mgradient I f x) := by
  have hgnz : mgradient I f x ≠ 0 := mt mgradient_eq_zero_iff.1 hx
  have hnorm : 0 < ‖mgradient I f x‖ := norm_pos_iff.mpr hgnz
  refine ⟨?_, ?_⟩
  · rw [morseLorentzianBilin_apply_mgradient_self]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hζ) (pow_pos hnorm 4)
  · rw [mvfderiv_apply_mgradient, real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos hnorm

/-! #### Angle Characterizations (`lem:zetatheta`) -/

theorem isMorseTimelikeVector_iff_inner_sq_gt (f : M → ℝ) (ζ : ℝ) (x : M)
    (v : TangentSpace I x) :
    IsMorseTimelikeVector I f ζ x v ↔
      ‖mgradient I f x‖ ^ 2 * ‖v‖ ^ 2 < ζ * inner ℝ (mgradient I f x) v ^ 2 := by
  rw [isMorseTimelikeVector_iff, morseLorentzianBilin_apply_eq_inner, real_inner_self_eq_norm_sq,
    sub_lt_zero, mul_assoc, ← sq]

private theorem cos_angle_v_mgradient (f : M → ℝ) (x : M) (v : TangentSpace I x) :
    Real.cos (InnerProductGeometry.angle v (mgradient I f x)) *
        (‖v‖ * ‖mgradient I f x‖) =
      inner ℝ (mgradient I f x) v := by
  rw [InnerProductGeometry.cos_angle_mul_norm_mul_norm, real_inner_comm]

theorem morseLorentzianBilin_eq_zero_iff {f : M → ℝ} {ζ : ℝ} (hζ : 0 < ζ) {x : M}
    (hx : mvfderiv I f x ≠ 0) {v : TangentSpace I x} (hv : v ≠ 0) :
    morseLorentzianBilin I f ζ x v v = 0 ↔
      Real.cos (InnerProductGeometry.angle v (mgradient I f x)) = (Real.sqrt ζ)⁻¹ ∨
        Real.cos (InnerProductGeometry.angle v (mgradient I f x)) = -(Real.sqrt ζ)⁻¹ := by
  have hg : mgradient I f x ≠ 0 := mt mgradient_eq_zero_iff.1 hx
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hng : 0 < ‖mgradient I f x‖ := norm_pos_iff.mpr hg
  have hprod : 0 < ‖v‖ * ‖mgradient I f x‖ := mul_pos hnv hng
  have hsq : Real.sqrt ζ ^ 2 = ζ := Real.sq_sqrt hζ.le
  rw [morseLorentzianBilin_apply_eq_inner, real_inner_self_eq_norm_sq,
    ← cos_angle_v_mgradient]
  set c : ℝ := Real.cos (InnerProductGeometry.angle v (mgradient I f x))
  have hfactor : ‖mgradient I f x‖ ^ 2 * ‖v‖ ^ 2 -
      ζ * (c * (‖v‖ * ‖mgradient I f x‖)) * (c * (‖v‖ * ‖mgradient I f x‖)) =
      (‖v‖ * ‖mgradient I f x‖) ^ 2 * (1 - ζ * c ^ 2) := by
    ring
  rw [hfactor, mul_eq_zero, or_iff_right (pow_ne_zero 2 hprod.ne'), sub_eq_zero, eq_comm]
  have hsqrt_ne : Real.sqrt ζ ≠ 0 := (Real.sqrt_pos.mpr hζ).ne'
  conv_lhs => rw [← hsq, ← mul_pow]
  rw [show (1 : ℝ) = 1 ^ 2 by norm_num, sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro (h | h)
    · left; exact eq_inv_of_mul_eq_one_right (by linarith)
    · right; exact neg_eq_iff_eq_neg.1 (eq_inv_of_mul_eq_one_right (by linarith))
  · rintro (h | h)
    · left; rw [h, mul_inv_cancel₀ hsqrt_ne]
    · right; rw [h, mul_neg, mul_inv_cancel₀ hsqrt_ne]

theorem isMorseFutureTimelikeVector_iff_angle {f : M → ℝ} {ζ : ℝ} (hζ : 1 < ζ) {x : M}
    (v : TangentSpace I x) :
    IsMorseFutureTimelikeVector I f ζ x v ↔
      InnerProductGeometry.angle v (mgradient I f x) < Real.arccos (Real.sqrt ζ)⁻¹ := by
  have hsqrt_gt : 1 < Real.sqrt ζ := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hζ
  have hinv_pos : 0 < (Real.sqrt ζ)⁻¹ := inv_pos.mpr (zero_lt_one.trans hsqrt_gt)
  have hinv_lt : (Real.sqrt ζ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsqrt_gt
  have harccos_lt : Real.arccos (Real.sqrt ζ)⁻¹ < Real.pi / 2 := by
    rw [← Real.arccos_zero]
    exact Real.arccos_lt_arccos (by norm_num) hinv_pos hinv_lt.le
  by_cases hv : v = 0
  · subst hv
    simp only [InnerProductGeometry.angle_zero_left]
    exact ⟨fun h ↦ (h.ne_zero rfl).elim, fun h ↦ absurd h (not_lt.mpr harccos_lt.le)⟩
  by_cases hg : mgradient I f x = 0
  · have hx : mvfderiv I f x = 0 := mgradient_eq_zero_iff.1 hg
    simp only [hg, InnerProductGeometry.angle_zero_right]
    exact ⟨fun h ↦ (h.mvfderiv_ne_zero hx).elim, fun h ↦ absurd h (not_lt.mpr harccos_lt.le)⟩
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hng : 0 < ‖mgradient I f x‖ := norm_pos_iff.mpr hg
  have hprod : 0 < ‖v‖ * ‖mgradient I f x‖ := mul_pos hnv hng
  set θ : ℝ := InnerProductGeometry.angle v (mgradient I f x)
  have hθ0 : 0 ≤ θ := InnerProductGeometry.angle_nonneg _ _
  have hθπ : θ ≤ Real.pi := InnerProductGeometry.angle_le_pi _ _
  have hinner : mvfderiv I f x v = Real.cos θ * (‖v‖ * ‖mgradient I f x‖) := by
    rw [← inner_mgradient, cos_angle_v_mgradient]
  have hbil : morseLorentzianBilin I f ζ x v v =
      (‖v‖ * ‖mgradient I f x‖) ^ 2 * (1 - ζ * Real.cos θ ^ 2) := by
    rw [morseLorentzianBilin_apply_eq_inner, real_inner_self_eq_norm_sq, ← cos_angle_v_mgradient]
    ring
  rw [isMorseFutureTimelikeVector_iff, hbil, hinner]
  rw [mul_neg_iff, mul_pos_iff_of_pos_right hprod]
  have hsq : Real.sqrt ζ ^ 2 = ζ := Real.sq_sqrt (by linarith)
  have hcos_iff : Real.cos θ > (Real.sqrt ζ)⁻¹ ↔ θ < Real.arccos (Real.sqrt ζ)⁻¹ := by
    have h := (Real.strictAntiOn_cos.lt_iff_gt
      ⟨Real.arccos_nonneg (Real.sqrt ζ)⁻¹, Real.arccos_le_pi (Real.sqrt ζ)⁻¹⟩
      ⟨hθ0, hθπ⟩).symm
    rw [Real.cos_arccos (by linarith) hinv_lt.le] at h
    exact h.symm
  constructor
  · rintro ⟨h1, hcos⟩
    have hlt : 1 - ζ * Real.cos θ ^ 2 < 0 := by
      rcases h1 with ⟨_, h⟩ | ⟨hneg, _⟩
      · exact h
      · exact absurd hneg (not_lt.mpr (sq_nonneg _))
    have hprod_gt : 1 < (Real.sqrt ζ * Real.cos θ) ^ 2 := by
      rw [mul_pow, hsq]; linarith
    have hmul_pos : 0 < Real.sqrt ζ * Real.cos θ := mul_pos (zero_lt_one.trans hsqrt_gt) hcos
    have hmul_gt : 1 < Real.sqrt ζ * Real.cos θ := by nlinarith
    exact hcos_iff.1 ((inv_lt_iff_one_lt_mul₀' (zero_lt_one.trans hsqrt_gt)).2 hmul_gt)
  · intro hθlt
    have hcos_gt := hcos_iff.2 hθlt
    have hcos_pos : 0 < Real.cos θ := hinv_pos.trans hcos_gt
    have hmul_gt : 1 < Real.sqrt ζ * Real.cos θ :=
      (inv_lt_iff_one_lt_mul₀' (zero_lt_one.trans hsqrt_gt)).1 hcos_gt
    have hprod_gt : 1 < (Real.sqrt ζ * Real.cos θ) ^ 2 := by nlinarith
    have hlt : 1 - ζ * Real.cos θ ^ 2 < 0 := by
      rw [mul_pow, hsq] at hprod_gt; linarith
    exact ⟨Or.inl ⟨pow_pos hprod 2, hlt⟩, hcos_pos⟩

theorem isMorseTimelikeVector_iff_angle {f : M → ℝ} {ζ : ℝ} (hζ : 1 < ζ) {x : M}
    (v : TangentSpace I x) :
    IsMorseTimelikeVector I f ζ x v ↔
      InnerProductGeometry.angle v (mgradient I f x) < Real.arccos (Real.sqrt ζ)⁻¹ ∨
        Real.pi - Real.arccos (Real.sqrt ζ)⁻¹ < InnerProductGeometry.angle v (mgradient I f x) := by
  have hsqrt_gt : 1 < Real.sqrt ζ := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hζ
  have hinv_pos : 0 < (Real.sqrt ζ)⁻¹ := inv_pos.mpr (zero_lt_one.trans hsqrt_gt)
  have hinv_lt : (Real.sqrt ζ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsqrt_gt
  have harccos_lt : Real.arccos (Real.sqrt ζ)⁻¹ < Real.pi / 2 := by
    rw [← Real.arccos_zero]
    exact Real.arccos_lt_arccos (by norm_num) hinv_pos hinv_lt.le
  by_cases hv : v = 0
  · subst hv
    simp only [InnerProductGeometry.angle_zero_left]
    exact ⟨fun h ↦ (h.ne_zero rfl).elim, fun h ↦ by
      rcases h with h | h <;> linarith⟩
  by_cases hg : mgradient I f x = 0
  · have hx : mvfderiv I f x = 0 := mgradient_eq_zero_iff.1 hg
    simp only [hg, InnerProductGeometry.angle_zero_right]
    exact ⟨fun h ↦ (h.mvfderiv_ne_zero hx).elim, fun h ↦ by
      rcases h with h | h <;> linarith⟩
  have hv_le : IsMorseTimelikeVector I f ζ x v ↔
      IsMorseFutureTimelikeVector I f ζ x v ∨ IsMorseFutureTimelikeVector I f ζ x (-v) := by
    rw [← isMorsePastTimelikeVector_iff_neg]
    constructor
    · intro h
      have hnv : mvfderiv I f x v ≠ 0 := by
        intro h0
        rw [isMorseTimelikeVector_iff, morseLorentzianBilin_apply, h0, mul_zero,
          sub_zero] at h
        linarith [mul_nonneg (sq_nonneg ‖mgradient I f x‖) (real_inner_self_nonneg (x := v))]
      rcases lt_or_gt_of_ne hnv with hlt | hgt
      · exact Or.inr ⟨h, hlt⟩
      · exact Or.inl ⟨h, hgt⟩
    · rintro (h | h)
      · exact h.1
      · exact h.1
  rw [hv_le, isMorseFutureTimelikeVector_iff_angle hζ v,
    isMorseFutureTimelikeVector_iff_angle hζ (-v), InnerProductGeometry.angle_neg_left]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (by linarith)

private theorem arccos_inv_sqrt_two : Real.arccos (Real.sqrt 2)⁻¹ = Real.pi / 4 := by
  have hcos : Real.cos (Real.pi / 4) = (Real.sqrt 2)⁻¹ := by
    rw [Real.cos_pi_div_four]
    have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    field_simp [hs]
    rw [Real.sq_sqrt zero_le_two]
  rw [← hcos, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

theorem isMorseTimelikeVector_zeta_two_iff_angle (f : M → ℝ) (x : M) (v : TangentSpace I x) :
    IsMorseTimelikeVector I f 2 x v ↔
      InnerProductGeometry.angle v (mgradient I f x) < Real.pi / 4 ∨
        3 * Real.pi / 4 < InnerProductGeometry.angle v (mgradient I f x) := by
  rw [isMorseTimelikeVector_iff_angle one_lt_two, arccos_inv_sqrt_two,
    show Real.pi - Real.pi / 4 = 3 * Real.pi / 4 by ring]

theorem isMorseFutureTimelikeVector_zeta_two_iff_angle (f : M → ℝ) (x : M)
    (v : TangentSpace I x) :
    IsMorseFutureTimelikeVector I f 2 x v ↔
      InnerProductGeometry.angle v (mgradient I f x) < Real.pi / 4 := by
  rw [isMorseFutureTimelikeVector_iff_angle one_lt_two, arccos_inv_sqrt_two]

end PointwiseCausal

/-! ### 3. Regular Locus Lorentzian Metric and Time Orientation -/

section RegularLocus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The **Morse regular locus** of a smooth function `f : M → ℝ`: the open subset of interior
points where `mvfderiv I f x ≠ 0`. -/
def MorseRegularLocus (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) : Opens M :=
  ⟨{x : M | I.IsInteriorPoint x ∧ mvfderiv I f x ≠ 0}, by
    have h1 : IsOpen (I.interior M) := I.isOpen_interior (n := (1 : WithTop ℕ∞)) one_ne_zero
    have h2 : IsOpen {x : M | mvfderiv I f x ≠ 0} := by
      convert (isClosed_criticalPoints (hf.of_le (by simp))).isOpen_compl using 1
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, mem_criticalPoints]
    have h1' : IsOpen {x : M | I.IsInteriorPoint x} := h1
    exact h1'.inter h2⟩

variable {I}

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
@[simp]
theorem mem_morseRegularLocus_iff {f : M → ℝ} {hf : ContMDiff I 𝓘(ℝ) ∞ f} {x : M} :
    x ∈ MorseRegularLocus I f hf ↔ I.IsInteriorPoint x ∧ mvfderiv I f x ≠ 0 := by
  rw [MorseRegularLocus]
  rfl

omit [FiniteDimensional ℝ E] in
private theorem contMDiff_riemannianBundle_inner :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun y : M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) y
        ((RiemannianBundle.g (E := fun z : M ↦ TangentSpace I z)).inner y)) := by
  obtain ⟨g, hg, heq⟩ :=
    IsContMDiffRiemannianBundle.exists_contMDiff (IB := I) (n := ∞) (F := E)
      (E := fun x : M ↦ TangentSpace I x)
  have hmetric (y : M) : g y =
      (RiemannianBundle.g (E := fun z : M ↦ TangentSpace I z)).inner y := by
    ext u w
    exact (heq y u w).symm
  simpa only [hmetric] using hg

private theorem contMDiff_morseLorentzianBilin (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (ζ : ℝ) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun y : M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) y
        (morseLorentzianBilin I f ζ y)) := by
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by
    simpa using (inferInstance : IsManifold I ∞ M)
  intro x
  have hgrad := contMDiff_mgradient (I := I) (n := ∞) (f := f) hf
  have hnormsq : ContMDiff I 𝓘(ℝ) ∞ (fun y : M ↦ ‖mgradient I f y‖ ^ 2) :=
    contMDiff_norm_sq_mgradient (I := I) (n := ∞) hf
  have hinner : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun y : M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) y
        (‖mgradient I f y‖ ^ 2 •
          (RiemannianBundle.g (E := fun z : M ↦ TangentSpace I z)).inner y)) x :=
    (hnormsq x).smul_section (contMDiff_riemannianBundle_inner x)
  have hsmul_eq (y : M) :
      (mvfderiv I f y).smulRight (mvfderiv I f y) =
        (innerSL ℝ (mgradient I f y)).smulRight (innerSL ℝ (mgradient I f y)) := by
    ext v w
    rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, smul_apply, innerSL_apply_apply, innerSL_apply_apply, inner_mgradient,
      smul_eq_mul, smul_eq_mul, inner_mgradient]
  have hrank1 : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun y : M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) y
        (ζ • ((mvfderiv I f y).smulRight (mvfderiv I f y)))) x := by
    have hp := ContMDiffAt.innerSL_smulRight_bundle (n := ∞)
      (σ := mgradient I f) (τ := mgradient I f) (hgrad x) (hgrad x)
    have hsm := (contMDiffAt_const (c := ζ)).smul_section hp
    have heq_rank1 :
        (fun y : M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) y
          (ζ • ((innerSL ℝ (mgradient I f y)).smulRight (innerSL ℝ (mgradient I f y))))) =
        (fun y : M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) y
          (ζ • ((mvfderiv I f y).smulRight (mvfderiv I f y)))) := by
      funext y
      simp only [hsmul_eq]
    exact heq_rank1 ▸ hsm
  have heq_bilin :
      (fun y : M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) y
        (‖mgradient I f y‖ ^ 2 •
          (RiemannianBundle.g (E := fun z : M ↦ TangentSpace I z)).inner y -
          ζ • ((mvfderiv I f y).smulRight (mvfderiv I f y)))) =
      (fun y : M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) y
        (morseLorentzianBilin I f ζ y)) := by
    funext y
    congr 1
  exact heq_bilin ▸ hinner.sub_section hrank1

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem nondegenerate_morseLorentzianBilin {f : M → ℝ} {ζ : ℝ} (hζ : 1 < ζ) {x : M}
    (hx : mvfderiv I f x ≠ 0) : (morseLorentzianBilin I f ζ x).toBilinForm.Nondegenerate := by
  have hg : mgradient I f x ≠ 0 := mt mgradient_eq_zero_iff.1 hx
  have hng2 : ‖mgradient I f x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
  have h1ζ : 1 - ζ ≠ 0 := sub_ne_zero.mpr (ne_of_lt hζ)
  have hker : ∀ v : TangentSpace I x, (∀ w, morseLorentzianBilin I f ζ x v w = 0) → v = 0 := by
    intro v hv
    have hvgrad : morseLorentzianBilin I f ζ x v (mgradient I f x) = 0 := hv (mgradient I f x)
    rw [morseLorentzianBilin_comm, morseLorentzianBilin_apply_mgradient_left] at hvgrad
    have hdv : mvfderiv I f x v = 0 := by
      rcases mul_eq_zero.1 hvgrad with h0 | h0
      · exfalso
        exact mul_ne_zero h1ζ hng2 h0
      · exact h0
    have hvv : morseLorentzianBilin I f ζ x v v = 0 := hv v
    rw [morseLorentzianBilin_apply, hdv, mul_zero, sub_zero, real_inner_self_eq_norm_sq,
      mul_eq_zero, or_iff_right hng2] at hvv
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 hvv)
  exact ⟨hker, fun v hv ↦ hker v fun w ↦ by rw [morseLorentzianBilin_comm]; exact hv w⟩

variable (I) in
/-- On the open regular locus `MorseRegularLocus I f hf`, `morseLorentzianBilin I f ζ` restricts
to a smooth nondegenerate symmetric bilinear metric for every `ζ > 1`. -/
def morseRegLorentzMetric (f : M → ℝ) {hf : ContMDiff I 𝓘(ℝ) ∞ f} (ζ : ℝ) (hζ : 1 < ζ) :
    ContMDiffNondegenerateMetric (I := I) (M := MorseRegularLocus I f hf) where
  toContMDiffSection :=
    ⟨restrictOpenTangentSpaceBilinear (morseLorentzianBilin I f ζ) (MorseRegularLocus I f hf),
      fun x ↦ contMDiffAt_restrictOpenTangentSpaceBilinear
        (contMDiff_morseLorentzianBilin f hf ζ x)⟩
  symm x := by
    have key : (restrictOpenTangentSpaceBilinear (morseLorentzianBilin I f ζ)
        (MorseRegularLocus I f hf) x).toBilinForm.IsSymm :=
      ⟨fun v w ↦ by
        simp only [ContinuousLinearMap.toBilinForm_apply, restrictOpenTangentSpaceBilinear_apply]
        exact morseLorentzianBilin_comm f ζ x _ _⟩
    exact key
  nondegenerate x := by
    have hx : mvfderiv I f (x : M) ≠ 0 := (mem_morseRegularLocus_iff.1 x.property).2
    have key : (restrictOpenTangentSpaceBilinear (morseLorentzianBilin I f ζ)
        (MorseRegularLocus I f hf) x).toBilinForm.Nondegenerate := by
      convert (nondegenerate_morseLorentzianBilin hζ hx).congr
        (tangentSpaceOpenEquiv (I := I) x).symm.toLinearEquiv using 1
      ext v w
      simp only [ContinuousLinearMap.toBilinForm_apply, restrictOpenTangentSpaceBilinear_apply,
        LinearMap.BilinForm.congr_apply, ContinuousLinearEquiv.toLinearEquiv_symm,
        LinearEquiv.symm_symm, ContinuousLinearEquiv.coe_toLinearEquiv]
    exact key

@[simp]
theorem morseRegLorentzMetric_apply {f : M → ℝ} {hf : ContMDiff I 𝓘(ℝ) ∞ f} {ζ : ℝ}
    (hζ : 1 < ζ) (x : MorseRegularLocus I f hf) (v w : TangentSpace I x) :
    morseRegLorentzMetric I f (hf := hf) ζ hζ x v w =
      morseLorentzianBilin I f ζ (x : M)
        (tangentSpaceOpenEquiv (I := I) x v) (tangentSpaceOpenEquiv (I := I) x w) :=
  restrictOpenTangentSpaceBilinear_apply _ _ x v w

/-- At every point of the regular locus, `morseRegLorentzMetric I f ζ hζ` (`1 < ζ`) has
Lorentzian signature `(Module.finrank ℝ E - 1, 1)`. -/
theorem isLorentzianMetric_morseRegLorentzMetric {f : M → ℝ} {hf : ContMDiff I 𝓘(ℝ) ∞ f}
    {ζ : ℝ} (hζ : 1 < ζ) :
    IsLorentzianMetric (Module.finrank ℝ E - 1) (morseRegLorentzMetric I f (hf := hf) ζ hζ) := by
  rw [isLorentzianMetric_iff]
  intro x
  have hx : mvfderiv I f (x : M) ≠ 0 := (mem_morseRegularLocus_iff.1 x.property).2
  set w : TangentSpace I (x : M) := mgradient I f (x : M)
  have hw : w ≠ 0 := mt mgradient_eq_zero_iff.1 hx
  have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let _ : FiniteDimensional ℝ (TangentSpace I (x : M)) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) (x : M)
  let _ := FiniteDimensional.completeSpace ℝ (TangentSpace I (x : M))
  set A : Submodule ℝ (TangentSpace I (x : M)) := Submodule.span ℝ {w}
  set B : Submodule ℝ (TangentSpace I (x : M)) := Aᗮ
  have hAB : IsCompl A B := A.isCompl_orthogonal
  have hdimA : Module.finrank ℝ A = 1 := finrank_span_singleton hw
  have hdim_sum := Submodule.finrank_add_eq_of_isCompl hAB
  have hrankM : Module.finrank ℝ (TangentSpace I (x : M)) = Module.finrank ℝ E := rfl
  have hdimB : Module.finrank ℝ B = Module.finrank ℝ E - 1 := by omega
  let Q : QuadraticForm ℝ (TangentSpace I (x : M)) :=
    (morseLorentzianBilin I f ζ (x : M)).toBilinForm.toQuadraticMap
  have hQ_equiv : QuadraticMap.Equivalent
      (morseRegLorentzMetric I f (hf := hf) ζ hζ x).toBilinForm.toQuadraticMap Q := by
    refine ⟨{ toLinearEquiv := (tangentSpaceOpenEquiv (I := I) x).toLinearEquiv
              map_app' := fun v ↦ ?_ }⟩
    simp only [Q, LinearMap.BilinMap.toQuadraticMap_apply, ContinuousLinearMap.toBilinForm_apply,
      morseRegLorentzMetric_apply]
    rfl
  have hnegA : ((-Q).restrict A).PosDef := by
    rintro ⟨v, hv⟩ hv0
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    have hc : c ≠ 0 := by rintro rfl; exact hv0 (by simp)
    rw [QuadraticMap.restrict_apply, neg_apply, LinearMap.BilinMap.toQuadraticMap_apply,
      ContinuousLinearMap.toBilinForm_apply]
    dsimp only
    simp only [map_smul, smul_apply, smul_eq_mul]
    change 0 < -(c * (c * morseLorentzianBilin I f ζ (x : M)
      (mgradient I f (x : M)) (mgradient I f (x : M))))
    rw [morseLorentzianBilin_apply_mgradient_self]
    have hpos : 0 < (c * c) * ((ζ - 1) * ‖w‖ ^ 4) :=
      mul_pos (mul_self_pos.mpr hc) (mul_pos (sub_pos.mpr hζ) (pow_pos hnw 4))
    simpa only [w] using by linarith
  have hposB : (Q.restrict B).PosDef := by
    rintro ⟨u, hu⟩ hu0
    have hu_ne : u ≠ 0 := by simpa only [ne_eq, Submodule.mk_eq_zero] using hu0
    have hwu : inner ℝ w u = 0 :=
      (Submodule.mem_orthogonal A u).1 hu w (Submodule.mem_span_singleton_self w)
    have hdu : mvfderiv I f (x : M) u = 0 := by rwa [← inner_mgradient]
    rw [QuadraticMap.restrict_apply, LinearMap.BilinMap.toQuadraticMap_apply,
      ContinuousLinearMap.toBilinForm_apply, morseLorentzianBilin_apply, hdu, mul_zero,
      sub_zero, real_inner_self_eq_norm_sq]
    exact mul_pos (sq_pos_of_pos hnw) (sq_pos_of_pos (norm_pos_iff.mpr hu_ne))
  have hsigNeg : sigNeg Q = 1 := by
    rw [← hdimA]
    exact QuadraticForm.sigNeg_eq_finrank_of_isCompl_of_negDef Q hAB hnegA fun u hu ↦ by
      rcases eq_or_ne u 0 with rfl | hu0
      · simp
      · exact (hposB ⟨u, hu⟩ (by simpa only [ne_eq, Submodule.mk_eq_zero])).le
  have hsigPos : sigPos Q = Module.finrank ℝ E - 1 := by
    have hnd : Q.Nondegenerate :=
      (nondegenerate_morseLorentzianBilin hζ hx).toQuadraticMap
        (LinearMap.BilinForm.isSymm_iff_flip.mp (isSymm_morseLorentzianBilin (I := I) f ζ x))
    have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Q hnd
    rw [hsigNeg, hrankM] at hsum
    omega
  refine Prod.ext ?_ ?_
  · rw [ContMDiffNondegenerateMetric.signature_fst, hQ_equiv.sigPos_eq, hsigPos]
  · rw [ContMDiffNondegenerateMetric.signature_snd, hQ_equiv.sigNeg_eq, hsigNeg]

variable (I) in
/-- The canonical **future time orientation** on `MorseRegularLocus I f hf` induced by the
Riemannian gradient `mgradient I f`. -/
def morseTimeOrientation (f : M → ℝ) {hf : ContMDiff I 𝓘(ℝ) ∞ f} (ζ : ℝ) (hζ : 1 < ζ) :
    TimeOrientation (morseRegLorentzMetric I f (hf := hf) ζ hζ) where
  timeField :=
    let _ := instRiemannianBundleOpen (I := I) (MorseRegularLocus I f hf)
    let _ := instIsContMDiffRiemannianBundleOpen (I := I) (n := ∞) (MorseRegularLocus I f hf)
    let _ : IsManifold I ((∞ : ℕ∞ω) + 1) (MorseRegularLocus I f hf) := by
      simpa using (inferInstance : IsManifold I ∞ (MorseRegularLocus I f hf))
    ⟨fun x ↦ mgradient I (f ∘ Subtype.val) x,
      contMDiff_mgradient (I := I) (n := ∞) (hf.comp contMDiff_subtypeVal)⟩
  timelike x := by
    let _ := instRiemannianBundleOpen (I := I) (MorseRegularLocus I f hf)
    have hx : mvfderiv I f (x : M) ≠ 0 := (mem_morseRegularLocus_iff.1 x.property).2
    have hgrad : tangentSpaceOpenEquiv (I := I) x (mgradient I (f ∘ Subtype.val) x) =
        mgradient I f (x : M) := by
      apply ext_inner_right ℝ
      intro v
      have hinner_eq : ∀ a b : TangentSpace I x,
          inner ℝ (tangentSpaceOpenEquiv (I := I) x a) (tangentSpaceOpenEquiv (I := I) x b) =
            inner ℝ a b := fun a b ↦
        (inner_tangentSpace_open (I := I) (MorseRegularLocus I f hf) x a b).symm
      have hd_sub : MDifferentiableAt I I
          (Subtype.val : MorseRegularLocus I f hf → M) x :=
        contMDiff_subtypeVal.mdifferentiableAt one_ne_zero
      have hd_f : MDifferentiableAt I 𝓘(ℝ) f (x : M) :=
        (hf (x : M)).mdifferentiableAt (by simp)
      rw [← ContinuousLinearEquiv.apply_symm_apply (tangentSpaceOpenEquiv (I := I) x) v,
        hinner_eq, inner_mgradient, mvfderiv_comp_apply x hd_f hd_sub, mfderiv_subtype_val,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply, inner_mgradient]
    change morseRegLorentzMetric I f (hf := hf) ζ hζ x (mgradient I (f ∘ Subtype.val) x)
      (mgradient I (f ∘ Subtype.val) x) < 0
    rw [morseRegLorentzMetric_apply, hgrad, morseLorentzianBilin_apply_mgradient_self]
    have hnorm : 0 < ‖mgradient I f (x : M)‖ :=
      norm_pos_iff.mpr (mt mgradient_eq_zero_iff.1 hx)
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hζ) (pow_pos hnorm 4)

theorem tangentSpaceOpenEquiv_morseTimeOrientation_apply {f : M → ℝ}
    {hf : ContMDiff I 𝓘(ℝ) ∞ f} {ζ : ℝ} (hζ : 1 < ζ) (x : MorseRegularLocus I f hf) :
    tangentSpaceOpenEquiv (I := I) x (morseTimeOrientation I f (hf := hf) ζ hζ x) =
      mgradient I f (x : M) := by
  let _ := instRiemannianBundleOpen (I := I) (MorseRegularLocus I f hf)
  apply ext_inner_right ℝ
  intro v
  have hinner_eq : ∀ a b : TangentSpace I x,
      inner ℝ (tangentSpaceOpenEquiv (I := I) x a) (tangentSpaceOpenEquiv (I := I) x b) =
        inner ℝ a b := fun a b ↦
    (inner_tangentSpace_open (I := I) (MorseRegularLocus I f hf) x a b).symm
  have hd_sub : MDifferentiableAt I I
      (Subtype.val : MorseRegularLocus I f hf → M) x :=
    contMDiff_subtypeVal.mdifferentiableAt one_ne_zero
  have hd_f : MDifferentiableAt I 𝓘(ℝ) f (x : M) :=
    (hf (x : M)).mdifferentiableAt (by simp)
  change inner ℝ (tangentSpaceOpenEquiv (I := I) x (mgradient I (f ∘ Subtype.val) x)) v =
    inner ℝ (mgradient I f (x : M)) v
  rw [← ContinuousLinearEquiv.apply_symm_apply (tangentSpaceOpenEquiv (I := I) x) v,
    hinner_eq, inner_mgradient, mvfderiv_comp_apply x hd_f hd_sub, mfderiv_subtype_val,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply, inner_mgradient]

/-- On the regular locus, Lorentzian future-pointing timelikeness for `morseTimeOrientation`
matches `IsMorseFutureTimelikeVector` on the ambient manifold. -/
theorem isFutureTimelikeVector_morseTimeOrientation_iff {f : M → ℝ}
    {hf : ContMDiff I 𝓘(ℝ) ∞ f} {ζ : ℝ} (hζ : 1 < ζ) (x : MorseRegularLocus I f hf)
    (v : TangentSpace I x) :
    IsFutureTimelikeVector (morseTimeOrientation I f (hf := hf) ζ hζ) x v ↔
      IsMorseFutureTimelikeVector I f ζ (x : M) (tangentSpaceOpenEquiv (I := I) x v) := by
  have hx : mvfderiv I f (x : M) ≠ 0 := (mem_morseRegularLocus_iff.1 x.property).2
  have hgnz : mgradient I f (x : M) ≠ 0 := mt mgradient_eq_zero_iff.1 hx
  have hng2 : 0 < ‖mgradient I f (x : M)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hgnz)
  have h1ζ : 1 - ζ < 0 := sub_neg.mpr hζ
  rw [isFutureTimelikeVector_iff, isMorseFutureTimelikeVector_iff,
    morseRegLorentzMetric_apply, morseRegLorentzMetric_apply,
    tangentSpaceOpenEquiv_morseTimeOrientation_apply,
    morseLorentzianBilin_apply_mgradient_left]
  refine and_congr_right fun _ ↦ ?_
  have hneg : (1 - ζ) * ‖mgradient I f (x : M)‖ ^ 2 < 0 := mul_neg_of_neg_of_pos h1ζ hng2
  exact ⟨fun h ↦ pos_of_mul_neg_right h hneg.le, fun h ↦ mul_neg_of_neg_of_pos hneg h⟩

end RegularLocus

/-! ### 4. Quadratic Morse Functions on Euclidean Space and `FlatClosedBall` -/

section QuadraticMorse

/-- The canonical diagonal quadratic Morse function `z ↦ (1 / 2) ∑ i, a i * z i ^ 2` on
`EuclideanSpace ℝ (Fin d)`. -/
def quadraticMorseFun {d : ℕ} (a : Fin d → ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin d, a i * z i ^ 2

theorem quadraticMorseFun_def {d : ℕ} (a : Fin d → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    quadraticMorseFun a z = (1 / 2 : ℝ) * ∑ i : Fin d, a i * z i ^ 2 := by
  rw [quadraticMorseFun]

@[simp]
theorem quadraticMorseFun_apply {d : ℕ} (a : Fin d → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    quadraticMorseFun a z = (1 / 2 : ℝ) * ∑ i : Fin d, a i * z i ^ 2 := by
  rw [quadraticMorseFun]

theorem contDiff_quadraticMorseFun {d : ℕ} (a : Fin d → ℝ) {k : ℕ∞ω} :
    ContDiff ℝ k (quadraticMorseFun a) := by
  have hfun : quadraticMorseFun a = fun z : EuclideanSpace ℝ (Fin d) ↦
      (1 / 2 : ℝ) * ∑ i : Fin d, a i * (EuclideanSpace.proj i z) ^ 2 := by
    ext z; rw [quadraticMorseFun_def]; rfl
  rw [hfun]
  fun_prop

theorem hasFDerivAt_quadraticMorseFun {d : ℕ} (a : Fin d → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (quadraticMorseFun a)
      (innerSL ℝ (WithLp.toLp 2 (fun i : Fin d ↦ a i * z i))) z := by
  have hsum : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, a i * x i ^ 2)
      (∑ i : Fin d, (2 * a i * z i) •
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) z := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have hp := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).hasFDerivAt (x := z)
    have hp2 := hp.pow 2
    have hmul := hp2.const_mul (a i)
    refine hmul.congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one,
      pow_one]
    change a i * (2 * z i * v i) = 2 * a i * z i * v i
    ring
  have hfull :
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ∑ i : Fin d, a i * x i ^ 2)
        (innerSL ℝ (WithLp.toLp 2 (fun i : Fin d ↦ a i * z i))) z := by
    refine (hsum.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext v
    simp only [smul_apply, sum_apply, smul_eq_mul,
      innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (1 / 2 : ℝ) * (2 * a i * z i * v i) = v i * (a i * z i)
    ring
  exact hfull.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
    (quadraticMorseFun_apply a y).symm)

theorem fderiv_quadraticMorseFun_apply {d : ℕ} (a : Fin d → ℝ)
    (z v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (quadraticMorseFun a) z v = ∑ i : Fin d, a i * z i * v i := by
  rw [(hasFDerivAt_quadraticMorseFun a z).fderiv, innerSL_apply_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]
  change v i * (a i * z i) = a i * z i * v i
  ring

theorem gradient_quadraticMorseFun {d : ℕ} (a : Fin d → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    gradient (quadraticMorseFun a) z = WithLp.toLp 2 (fun i : Fin d ↦ a i * z i) := by
  apply ext_inner_right ℝ
  intro v
  rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient,
    (hasFDerivAt_quadraticMorseFun a z).fderiv, innerSL_apply_apply]

theorem mgradient_quadraticMorseFun {d : ℕ} (a : Fin d → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (quadraticMorseFun a) z =
      WithLp.toLp 2 (fun i : Fin d ↦ a i * z i) := by
  rw [mgradient_eq_gradient, gradient_quadraticMorseFun]

private def quadraticMorseBilin {d : ℕ} (a : Fin d → ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦
        LinearMap.toContinuousLinearMap
          { toFun := fun w ↦ (1 / 2 : ℝ) * ∑ i : Fin d, a i * v i * w i
            map_add' := fun w₁ w₂ ↦ by
              simp only [PiLp.add_apply]
              rw [← mul_add, ← Finset.sum_add_distrib]
              congr 1
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              ring
            map_smul' := fun c w ↦ by
              simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              ring }
      map_add' := fun v₁ v₂ ↦ by
        ext w
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          PiLp.add_apply, add_apply]
        rw [← mul_add, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      map_smul' := fun c v ↦ by
        ext w
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          PiLp.smul_apply, smul_eq_mul, smul_apply, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring }

private theorem quadraticMorseBilin_apply {d : ℕ} (a : Fin d → ℝ)
    (v w : EuclideanSpace ℝ (Fin d)) :
    quadraticMorseBilin a v w = (1 / 2 : ℝ) * ∑ i : Fin d, a i * v i * w i := rfl

private theorem isNondegenerateCriticalPoint_quadraticMorseFun_zero {d : ℕ} {a : Fin d → ℝ}
    (ha : ∀ i : Fin d, a i ≠ 0) :
    IsNondegenerateCriticalPoint (quadraticMorseFun a) 0 := by
  have hfun : quadraticMorseFun a = fun z ↦ quadraticMorseBilin a z z := by
    ext z
    simp only [quadraticMorseFun_apply, quadraticMorseBilin_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hfun]
  refine ContinuousLinearMap.isNondegenerateCriticalPoint_apply_self_of_flip_eq_self
    (quadraticMorseBilin a) ?_ ?_
  · ext v w
    simp only [ContinuousLinearMap.flip_apply, quadraticMorseBilin_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  · refine ContinuousLinearMap.isInvertible_iff_separatingLeft.2 ?_
    intro v hv
    ext i
    have hvi := hv (EuclideanSpace.single i 1)
    simp only [ContinuousLinearMap.toBilinForm_apply, quadraticMorseBilin_apply,
      PiLp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at hvi
    have h0 : a i * v i = 0 := by linarith
    exact (mul_eq_zero.1 h0).resolve_left (ha i)

theorem isBoundaryFreeMorse_quadraticMorseFun {d : ℕ} {a : Fin d → ℝ}
    (ha : ∀ i : Fin d, a i ≠ 0) :
    IsBoundaryFreeMorse 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (quadraticMorseFun a) := by
  refine ⟨(contDiff_quadraticMorseFun a).contMDiff,
    fun _ _ ↦ BoundarylessManifold.isInteriorPoint, fun z hz ↦ ?_⟩
  have hfz : fderiv ℝ (quadraticMorseFun a) z = 0 := by
    ext v
    have h0 := congrArg (fun L : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) z →L[ℝ] ℝ ↦
      L ((NormedSpace.fromTangentSpace z).symm v)) hz
    simpa only [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply, zero_apply] using h0
  have hz0 : z = 0 := by
    ext i
    have h0 := congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦
      L (EuclideanSpace.single i 1)) hfz
    rw [fderiv_quadraticMorseFun_apply, zero_apply] at h0
    simp only [PiLp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at h0
    exact (mul_eq_zero.1 h0).resolve_left (ha i)
  subst hz0
  rw [isManifoldNondegenerateCriticalPoint_modelSpace_iff]
  exact isNondegenerateCriticalPoint_quadraticMorseFun_zero ha

private theorem hessianQuadraticForm_quadraticMorseFun_zero {d : ℕ} (a : Fin d → ℝ) :
    hessianQuadraticForm (quadraticMorseFun a) 0 =
      (QuadraticMap.weightedSumSquares ℝ a).comp
        (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap := by
  have hf1 : fderiv ℝ (quadraticMorseFun a) =
      fun z ↦ innerSL ℝ (WithLp.toLp 2 (fun i : Fin d ↦ a i * z i)) := by
    funext z
    exact (hasFDerivAt_quadraticMorseFun a z).fderiv
  let D : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun z ↦ WithLp.toLp 2 (fun i : Fin d ↦ a i * z i)
        map_add' := fun x y ↦ by ext i; simp [mul_add]
        map_smul' := fun c x ↦ by ext i; simp [mul_left_comm] }
  have hlin : (fun z : EuclideanSpace ℝ (Fin d) ↦
      innerSL ℝ (WithLp.toLp 2 (fun i : Fin d ↦ a i * z i))) =
      (innerSL ℝ (E := EuclideanSpace ℝ (Fin d))).comp D := rfl
  have hf2 : fderiv ℝ (fderiv ℝ (quadraticMorseFun a)) 0 =
      (innerSL ℝ (E := EuclideanSpace ℝ (Fin d))).comp D := by
    rw [hf1, hlin]
    exact ContinuousLinearMap.fderiv _
  ext v
  simp only [hessianQuadraticForm_apply, hf2, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, innerSL_apply_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, QuadraticMap.comp_apply,
    QuadraticMap.weightedSumSquares_apply, LinearEquiv.coe_toLinearMap, WithLp.linearEquiv_apply,
    smul_eq_mul, D]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change v i * (a i * v i) = a i * (v i * v i)
  ring

theorem manifoldMorseIndex_quadraticMorseFun_zero {d : ℕ} (a : Fin d → ℝ) :
    manifoldMorseIndex 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (quadraticMorseFun a) 0 =
      {i : Fin d | a i < 0}.ncard := by
  rw [manifoldMorseIndex_modelSpace, morseIndex_def, hessianQuadraticForm_quadraticMorseFun_zero]
  exact QuadraticForm.sigNeg_of_equiv_weightedSumSquares
    ⟨(QuadraticMap.isometryEquivOfCompLinearEquiv (QuadraticMap.weightedSumSquares ℝ a)
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ))).symm⟩

theorem morseCoindex_quadraticMorseFun_zero {d : ℕ} (a : Fin d → ℝ) :
    morseCoindex 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (quadraticMorseFun a) 0 =
      {i : Fin d | 0 < a i}.ncard := by
  have hneg : -quadraticMorseFun a = quadraticMorseFun (-a) := by
    ext z
    simp only [Pi.neg_apply, quadraticMorseFun_apply, Finset.sum_neg_distrib, mul_neg, neg_mul]
  rw [morseCoindex_def, hneg, manifoldMorseIndex_quadraticMorseFun_zero]
  congr 1
  ext i
  simp

/-- The pullback of `quadraticMorseFun a` to `FlatClosedBall n`. -/
def flatClosedBallQuadraticMorseFun {n : ℕ} (a : Fin (n + 1) → ℝ) : FlatClosedBall n → ℝ :=
  quadraticMorseFun a ∘ flatClosedBallVal n

theorem flatClosedBallQuadraticMorseFun_def {n : ℕ} (a : Fin (n + 1) → ℝ)
    (x : FlatClosedBall n) :
    flatClosedBallQuadraticMorseFun a x = quadraticMorseFun a (flatClosedBallVal n x) := by
  rw [flatClosedBallQuadraticMorseFun]; rfl

@[simp]
theorem flatClosedBallQuadraticMorseFun_apply {n : ℕ} (a : Fin (n + 1) → ℝ)
    (x : FlatClosedBall n) :
    flatClosedBallQuadraticMorseFun a x = quadraticMorseFun a (flatClosedBallVal n x) := by
  rw [flatClosedBallQuadraticMorseFun]; rfl

private theorem isInvertible_fderiv_flatClosedBallVal_comp_extChartAt_symm {n : ℕ}
    {x : FlatClosedBall n} (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) :
    (fderiv ℝ (flatClosedBallVal n ∘ (extChartAt (𝓡∂ (n + 1)) x).symm)
      (extChartAt (𝓡∂ (n + 1)) x x)).IsInvertible := by
  have hfw := TauCeti.fderivWithin_comp_extChartAt_symm (I := 𝓡∂ (n + 1))
    (f := flatClosedBallVal n) x (mem_extChartAt_source x)
  have hnhds : range (𝓡∂ (n + 1)) ∈ 𝓝 (extChartAt (𝓡∂ (n + 1)) x x) :=
    range_mem_nhds_isInteriorPoint hx
  rw [fderivWithin_of_mem_nhds hnhds] at hfw
  obtain ⟨e, he⟩ := (isLocalRiemannianIsometry_flatClosedBallVal n).isInvertible_mfderiv x
  let e' : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    { toFun := e
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_add' := e.map_add
      map_smul' := e.map_smul
      continuous_toFun := e.continuous
      continuous_invFun := e.symm.continuous }
  have heq : fderiv ℝ (flatClosedBallVal n ∘ (extChartAt (𝓡∂ (n + 1)) x).symm)
      (extChartAt (𝓡∂ (n + 1)) x x) = e'.toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hfw_v := ContinuousLinearMap.ext_iff.1 hfw v
    have ht_v := tangentCoordChange_self (I := 𝓡∂ (n + 1)) (x := x) (mem_extChartAt_source x)
      (v := v)
    have he_v := ContinuousLinearMap.ext_iff.1 he v
    change fderiv ℝ (flatClosedBallVal n ∘ (extChartAt (𝓡∂ (n + 1)) x).symm)
      (extChartAt (𝓡∂ (n + 1)) x x) v = (e : TangentSpace (𝓡∂ (n + 1)) x →L[ℝ]
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (flatClosedBallVal n x)) v
    rw [he_v, hfw_v]
    change mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (flatClosedBallVal n) x
      (tangentCoordChange (𝓡∂ (n + 1)) x x x v) = _
    rw [ht_v]
  exact heq ▸ ⟨e', rfl⟩

private theorem contDiffAt_flatClosedBallVal_comp_extChartAt_symm {n : ℕ}
    {x : FlatClosedBall n} (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) :
    ContDiffAt ℝ 2 (flatClosedBallVal n ∘ (extChartAt (𝓡∂ (n + 1)) x).symm)
      (extChartAt (𝓡∂ (n + 1)) x x) := by
  have hcm := (contMDiff_flatClosedBallVal n (k := 2)).contMDiffAt (x := x)
  exact hcm.contDiffAt_comp_extChartAt_symm_of_isInteriorPoint hx

theorem isBoundaryFreeMorse_flatClosedBallQuadraticMorseFun {n : ℕ} {a : Fin (n + 1) → ℝ}
    (ha : ∀ i : Fin (n + 1), a i ≠ 0) :
    IsBoundaryFreeMorse (𝓡∂ (n + 1)) (flatClosedBallQuadraticMorseFun a) := by
  have hsm : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (flatClosedBallQuadraticMorseFun a) := by
    rw [show flatClosedBallQuadraticMorseFun a = quadraticMorseFun a ∘ flatClosedBallVal n from
      funext fun x ↦ flatClosedBallQuadraticMorseFun_def a x]
    exact contMDiff_comp_flatClosedBallVal (contDiff_quadraticMorseFun a)
  have hcrit_zero : ∀ x : FlatClosedBall n,
      mvfderiv (𝓡∂ (n + 1)) (flatClosedBallQuadraticMorseFun a) x = 0 →
        flatClosedBallVal n x = 0 := by
    intro x hx
    have hmd_val : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        (flatClosedBallVal n) x :=
      (contMDiff_flatClosedBallVal n (k := 1)).mdifferentiable one_ne_zero x
    have hmd_q : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 𝓘(ℝ)
        (quadraticMorseFun a) (flatClosedBallVal n x) :=
      (contDiff_quadraticMorseFun a (k := 1)).differentiable one_ne_zero _ |>.mdifferentiableAt
    have hfun : flatClosedBallQuadraticMorseFun a = quadraticMorseFun a ∘ flatClosedBallVal n :=
      funext fun y ↦ flatClosedBallQuadraticMorseFun_def a y
    have hcomp : mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ) (flatClosedBallQuadraticMorseFun a) x =
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 𝓘(ℝ) (quadraticMorseFun a)
          (flatClosedBallVal n x)).comp
          (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
            (flatClosedBallVal n) x) := by
      rw [hfun]
      exact mfderiv_comp x hmd_q hmd_val
    have hmf0 : mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ) (flatClosedBallQuadraticMorseFun a) x = 0 :=
      mvfderiv_eq_zero_iff.1 hx
    obtain ⟨e, he⟩ := (isLocalRiemannianIsometry_flatClosedBallVal n).isInvertible_mfderiv x
    rw [hcomp, ← he] at hmf0
    have hmf1 : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 𝓘(ℝ) (quadraticMorseFun a)
        (flatClosedBallVal n x) = 0 := by
      refine ContinuousLinearMap.ext fun w ↦ ?_
      have hv := congrArg (fun L : TangentSpace (𝓡∂ (n + 1)) x →L[ℝ]
          TangentSpace 𝓘(ℝ) (flatClosedBallQuadraticMorseFun a x) ↦ L (e.symm w)) hmf0
      change (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 𝓘(ℝ) (quadraticMorseFun a)
        (flatClosedBallVal n x)) (e (e.symm w)) = 0 at hv
      rwa [ContinuousLinearEquiv.apply_symm_apply] at hv
    have hmvf : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (quadraticMorseFun a)
        (flatClosedBallVal n x) = 0 := mvfderiv_eq_zero_iff.2 hmf1
    have hfq : fderiv ℝ (quadraticMorseFun a) (flatClosedBallVal n x) = 0 := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      have hv := congrArg (fun L : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
          (flatClosedBallVal n x) →L[ℝ] ℝ ↦
            L ((NormedSpace.fromTangentSpace (flatClosedBallVal n x)).symm v)) hmvf
      rw [mvfderiv_eq_fderiv] at hv
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply, zero_apply] using hv
    ext i
    have h0 := congrArg (fun L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ ↦
      L (EuclideanSpace.single i 1)) hfq
    rw [fderiv_quadraticMorseFun_apply, zero_apply] at h0
    simp only [PiLp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at h0
    exact (mul_eq_zero.1 h0).resolve_left (ha i)
  refine ⟨hsm, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hv0 := hcrit_zero x hx
    change x ∈ (𝓡∂ (n + 1)).interior (FlatClosedBall n)
    rw [mem_interior_flatClosedBall_iff, hv0, norm_zero]
    exact zero_lt_one
  · have hv0 := hcrit_zero x hx
    have hint : (𝓡∂ (n + 1)).IsInteriorPoint x := by
      change x ∈ (𝓡∂ (n + 1)).interior (FlatClosedBall n)
      rw [mem_interior_flatClosedBall_iff, hv0, norm_zero]
      exact zero_lt_one
    have hfun : flatClosedBallQuadraticMorseFun a = quadraticMorseFun a ∘ flatClosedBallVal n :=
      funext fun y ↦ flatClosedBallQuadraticMorseFun_def a y
    rw [isManifoldNondegenerateCriticalPoint_iff, hfun, Function.comp_assoc]
    have hbase : (flatClosedBallVal n ∘ (extChartAt (𝓡∂ (n + 1)) x).symm)
        (extChartAt (𝓡∂ (n + 1)) x x) = 0 := by
      simp only [Function.comp_apply, extChartAt_to_inv, hv0]
    refine (isNondegenerateCriticalPoint_comp_iff ?_ ?_ ?_).2 ?_
    · exact (contDiff_quadraticMorseFun a (k := 2)).contDiffAt
    · exact contDiffAt_flatClosedBallVal_comp_extChartAt_symm hint
    · exact isInvertible_fderiv_flatClosedBallVal_comp_extChartAt_symm hint
    · rw [hbase]
      exact isNondegenerateCriticalPoint_quadraticMorseFun_zero ha

theorem manifoldMorseIndex_flatClosedBallQuadraticMorseFun_of_val_eq_zero {n : ℕ}
    (a : Fin (n + 1) → ℝ) {x : FlatClosedBall n} (hx : flatClosedBallVal n x = 0) :
    manifoldMorseIndex (𝓡∂ (n + 1)) (flatClosedBallQuadraticMorseFun a) x =
      {i : Fin (n + 1) | a i < 0}.ncard := by
  have hint : (𝓡∂ (n + 1)).IsInteriorPoint x := by
    change x ∈ (𝓡∂ (n + 1)).interior (FlatClosedBall n)
    rw [mem_interior_flatClosedBall_iff, hx, norm_zero]
    exact zero_lt_one
  have hbase : (flatClosedBallVal n ∘ (extChartAt (𝓡∂ (n + 1)) x).symm)
      (extChartAt (𝓡∂ (n + 1)) x x) = 0 := by
    simp only [Function.comp_apply, extChartAt_to_inv, hx]
  have hcrit : fderiv ℝ (quadraticMorseFun a)
      ((flatClosedBallVal n ∘ (extChartAt (𝓡∂ (n + 1)) x).symm)
        (extChartAt (𝓡∂ (n + 1)) x x)) = 0 := by
    rw [hbase]
    ext v
    simp [fderiv_quadraticMorseFun_apply]
  have hfun : flatClosedBallQuadraticMorseFun a = quadraticMorseFun a ∘ flatClosedBallVal n :=
    funext fun y ↦ flatClosedBallQuadraticMorseFun_def a y
  rw [manifoldMorseIndex_def, hfun, Function.comp_assoc,
    morseIndex_comp (contDiff_quadraticMorseFun a (k := 2)).contDiffAt
      (contDiffAt_flatClosedBallVal_comp_extChartAt_symm hint) hcrit
      (isInvertible_fderiv_flatClosedBallVal_comp_extChartAt_symm hint),
    hbase, ← manifoldMorseIndex_modelSpace]
  exact manifoldMorseIndex_quadraticMorseFun_zero a

theorem manifoldMorseIndex_flatClosedBallQuadraticMorseFun_zero {n : ℕ} (a : Fin (n + 1) → ℝ) :
    manifoldMorseIndex (𝓡∂ (n + 1)) (flatClosedBallQuadraticMorseFun a)
        (WithMetric.toWithMetric (flatClosedBallMetric n)
          ⟨0, Metric.mem_closedBall_self zero_le_one⟩) =
      {i : Fin (n + 1) | a i < 0}.ncard :=
  manifoldMorseIndex_flatClosedBallQuadraticMorseFun_of_val_eq_zero a
    (flatClosedBallVal_toWithMetric n ⟨0, Metric.mem_closedBall_self zero_le_one⟩)

theorem morseCoindex_flatClosedBallQuadraticMorseFun_zero {n : ℕ} (a : Fin (n + 1) → ℝ) :
    morseCoindex (𝓡∂ (n + 1)) (flatClosedBallQuadraticMorseFun a)
        (WithMetric.toWithMetric (flatClosedBallMetric n)
          ⟨0, Metric.mem_closedBall_self zero_le_one⟩) =
      {i : Fin (n + 1) | 0 < a i}.ncard := by
  have hneg : -flatClosedBallQuadraticMorseFun a = flatClosedBallQuadraticMorseFun (-a) := by
    ext x
    simp only [Pi.neg_apply, flatClosedBallQuadraticMorseFun_apply, quadraticMorseFun_apply,
      Finset.sum_neg_distrib, mul_neg, neg_mul]
  rw [morseCoindex_def, hneg, manifoldMorseIndex_flatClosedBallQuadraticMorseFun_zero]
  congr 1
  ext i
  simp

end QuadraticMorse

end Lorentzian

end
