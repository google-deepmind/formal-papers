module

public import PaperLib.Geometry.PlanarCurve.LegendreCurve
public import PaperLib.Geometry.PlanarCurve.SupportFunction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Fourier.AbsolutelyContinuous
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Closed Unit-Normal Legendre Curves, Support Functions, and Fourier Area Identities

Support-function and Fourier-analytic geometry for closed planar Legendre curves in unit-speed
normal gauge (`ν = Geometry.unitOuterNormal`, `ℓ ≡ 1`) in `EuclideanSpace ℝ (Fin 2)` (following
Fukunaga–Takahashi and Li–Wang), built directly on the canonical planar curve carriers
`Geometry.rot90`, `Geometry.unitOuterNormal`, `Geometry.unitTangent`,
`Geometry.legendreMovingNormal`, `Geometry.legendreCurvatureL`, `Geometry.legendreCurvatureBeta`,
and `Geometry.IsLegendreCurveOn`:

1. Whole-line bridge lemmas connecting the canonical unit circle frame `(unitOuterNormal,
   unitTangent)` with `rot90` and `IsLegendreCurveOn · · Set.univ`, together with chain-rule
   transformation laws for `legendreCurvatureL` and `legendreCurvatureBeta`.
2. `ℓ`-convex Legendre curves (`Geometry.IsEllConvexLegendreCurve`) and unit-`ℓ` gauge
   normalization under orientation-preserving reparametrization.
3. Closed unit-normal Legendre curves (`Geometry.IsClosedUnitLegendreCurve`), the bijection with
   smooth `2π`-periodic support functions (`Geometry.legendreSupportFun`,
   `Geometry.curveOfSupportFun`), and the variation-of-parameters periodic closure criterion for
   `β = p + p''`.
4. Algebraic length and algebraic area (`Geometry.algebraicLength`, `Geometry.algebraicArea`),
   Steiner point centering (`Geometry.steinerPoint`, `Geometry.centeredSupportFun`), and the
   Fourier–Parseval series representation of algebraic area (`Geometry.hasSum_algebraicArea`).

## Main declarations

* `Geometry.contDiff_unitOuterNormal`, `Geometry.contDiff_unitTangent`,
  `Geometry.periodic_unitOuterNormal`, `Geometry.periodic_unitTangent`,
  `Geometry.range_unitOuterNormal`, `Geometry.range_add_smul_unitOuterNormal`,
  `Geometry.rot90_unitOuterNormal`, `Geometry.legendreMovingNormal_unitOuterNormal`,
  `Geometry.legendreCurvatureL_unitOuterNormal`
* `Geometry.isLegendreCurveOn_univ_iff`, `Geometry.IsLegendreCurveOn.deriv_normal_univ`,
  `Geometry.IsLegendreCurveOn.deriv_movingNormal_univ`,
  `Geometry.IsLegendreCurveOn.deriv_curve_univ`,
  `Geometry.legendreCurvatureL_comp`, `Geometry.legendreCurvatureBeta_comp`
* `Geometry.IsEllConvexLegendreCurve`,
  `Geometry.IsEllConvexLegendreCurve.comp_of_deriv_pos`,
  `Geometry.IsEllConvexLegendreCurve.legendreCurvatureL_comp_eq_one_of_deriv_eq_inv`
* `Geometry.IsClosedUnitLegendreCurve`, `Geometry.legendreSupportFun`,
  `Geometry.curveOfSupportFun`, `Geometry.curveOfSupportFun_legendreSupportFun`,
  `Geometry.legendreCurvatureBeta_eq_supportFun_add_deriv_deriv`,
  `Geometry.isClosedUnitLegendreCurve_curveOfSupportFun`
* `Geometry.exists_periodic_supportFun_iff_integral_cos_sin_eq_zero`,
  `Geometry.exists_isClosedUnitLegendreCurve_with_legendreCurvatureBeta_iff`
* `Geometry.algebraicLength`, `Geometry.algebraicArea`, `Geometry.steinerPoint`,
  `Geometry.centeredSupportFun`, `Geometry.supportMean`, `Geometry.supportCosCoeff`,
  `Geometry.supportSinCoeff`, `Geometry.hasSum_algebraicArea_curveOfSupportFun`,
  `Geometry.hasSum_algebraicArea`

## References

* Yunlong Yang, Yanwen Zhao, Jianbo Fang, Yanlong Zhang, *On length-preserving and
  area-preserving inverse curvature flow of planar curves with singularities*, arXiv:2404.11872
  (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set intervalIntegral
open scoped ContDiff InnerProductSpace Topology

namespace Geometry

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

private lemma inner_eq_coord (u v : ℝ²) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma norm_sq_eq_coord (v : ℝ²) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_coord]; ring

private lemma deriv_eq_of_eq {f g : ℝ → ℝ} {f' θ : ℝ} (hd : HasDerivAt g f' θ)
    (hfg : ∀ s, f s = g s) : deriv f θ = f' := by
  rw [funext hfg]; exact hd.deriv

private lemma integral_two_pi_eq_sub (F f : ℝ → ℝ) (hF : ∀ θ, HasDerivAt F (f θ) θ)
    (hf : Continuous f) : ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ = F (2 * Real.pi) - F 0 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hF θ) (hf.intervalIntegrable _ _)

private lemma integral_two_pi_add (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), (f θ + g θ)) =
      (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ) + ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ :=
  intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

private lemma integral_two_pi_sub (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), (f θ - g θ)) =
      (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ) - ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ :=
  intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

private lemma contDiff_toLp_fin2 {n : WithTop ℕ∞} {f g : ℝ → ℝ}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun θ ↦ (WithLp.toLp 2 ![f θ, g θ] : ℝ²)) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.comp
    (contDiff_pi.mpr fun i ↦ by fin_cases i <;> assumption)

/-! ### 1. Bridge lemmas for the canonical planar frame and whole-line Legendre curves -/

section PlanarFrameBridge

/-- `unitOuterNormal` is `C^n` smooth for every `n`. -/
theorem contDiff_unitOuterNormal {n : WithTop ℕ∞} : ContDiff ℝ n unitOuterNormal := by
  rw [show unitOuterNormal = fun θ ↦ (WithLp.toLp 2 ![Real.cos θ, Real.sin θ] : ℝ²) from
    funext unitOuterNormal_def]
  exact contDiff_toLp_fin2 Real.contDiff_cos Real.contDiff_sin

/-- `unitTangent` is `C^n` smooth for every `n`. -/
theorem contDiff_unitTangent {n : WithTop ℕ∞} : ContDiff ℝ n unitTangent := by
  rw [show unitTangent = fun θ ↦ (WithLp.toLp 2 ![-Real.sin θ, Real.cos θ] : ℝ²) from
    funext unitTangent_def]
  exact contDiff_toLp_fin2 Real.contDiff_sin.neg Real.contDiff_cos

/-- `unitOuterNormal` is `2π`-periodic. -/
theorem periodic_unitOuterNormal : Function.Periodic unitOuterNormal (2 * Real.pi) :=
  unitOuterNormal_add_two_pi

/-- `unitTangent` is `2π`-periodic. -/
theorem periodic_unitTangent : Function.Periodic unitTangent (2 * Real.pi) :=
  unitTangent_add_two_pi

/-- `unitOuterNormal` is differentiable on `ℝ`. -/
theorem differentiable_unitOuterNormal : Differentiable ℝ unitOuterNormal :=
  fun θ ↦ (hasDerivAt_unitOuterNormal θ).differentiableAt

/-- `unitTangent` is differentiable on `ℝ`. -/
theorem differentiable_unitTangent : Differentiable ℝ unitTangent :=
  fun θ ↦ (hasDerivAt_unitTangent θ).differentiableAt

/-- The image of `unitOuterNormal` is the unit sphere `Metric.sphere 0 1` in `ℝ²`. -/
theorem range_unitOuterNormal : Set.range unitOuterNormal = Metric.sphere (0 : ℝ²) 1 := by
  ext v; simp only [Set.mem_range, Metric.mem_sphere, dist_zero_right]
  refine ⟨by rintro ⟨θ, rfl⟩; exact norm_unitOuterNormal θ, fun hv ↦ ?_⟩
  have hsq : v 0 ^ 2 + v 1 ^ 2 = 1 := by rw [← norm_sq_eq_coord, hv, one_pow]
  have hv0_le : v 0 ≤ 1 := by nlinarith [sq_nonneg (v 1)]
  have hv0_ge : -1 ≤ v 0 := by nlinarith [sq_nonneg (v 1)]
  have hsin_sq : 1 - v 0 ^ 2 = v 1 ^ 2 := by linarith
  by_cases hv1 : 0 ≤ v 1
  · refine ⟨Real.arccos (v 0), ?_⟩
    ext i; fin_cases i
    · simp [unitOuterNormal_def, Real.cos_arccos hv0_ge hv0_le]
    · simp [unitOuterNormal_def, Real.sin_arccos, hsin_sq, Real.sqrt_sq hv1]
  · push Not at hv1
    refine ⟨-Real.arccos (v 0), ?_⟩
    ext i; fin_cases i
    · simp [unitOuterNormal_def, Real.cos_neg, Real.cos_arccos hv0_ge hv0_le]
    · simp [unitOuterNormal_def, Real.sin_neg, Real.sin_arccos, hsin_sq, Real.sqrt_sq_eq_abs,
        abs_of_neg hv1]

/-- The image of `θ ↦ z₀ + c • unitOuterNormal θ` is `Metric.sphere z₀ |c|`. -/
theorem range_add_smul_unitOuterNormal (z₀ : ℝ²) (c : ℝ) :
    Set.range (fun θ ↦ z₀ + c • unitOuterNormal θ) = Metric.sphere z₀ |c| := by
  ext w; simp only [Set.mem_range, Metric.mem_sphere, dist_eq_norm]
  refine ⟨by rintro ⟨θ, rfl⟩; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      norm_unitOuterNormal, mul_one], fun hw ↦ ?_⟩
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [abs_zero, norm_eq_zero, sub_eq_zero] at hw; exact ⟨0, by simp [hw]⟩
  · have hu : c⁻¹ • (w - z₀) ∈ Metric.sphere (0 : ℝ²) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, hw,
        inv_mul_cancel₀ (abs_ne_zero.mpr hc)]
    rw [← range_unitOuterNormal] at hu; rcases hu with ⟨θ, hθ⟩
    exact ⟨θ, by rw [hθ, smul_inv_smul₀ hc, add_sub_cancel]⟩

/-- Applying `rot90` to `unitOuterNormal θ` gives `unitTangent θ`. -/
theorem rot90_unitOuterNormal (θ : ℝ) : rot90 (unitOuterNormal θ) = unitTangent θ := by
  ext i; fin_cases i <;> simp [unitOuterNormal_def, unitTangent_def]

/-- Applying `rot90` to `unitTangent θ` gives `-unitOuterNormal θ`. -/
theorem rot90_unitTangent (θ : ℝ) : rot90 (unitTangent θ) = -unitOuterNormal θ := by
  rw [← rot90_unitOuterNormal, rot90_rot90]

/-- The moving normal `legendreMovingNormal unitOuterNormal θ` equals `unitTangent θ`. -/
theorem legendreMovingNormal_unitOuterNormal (θ : ℝ) :
    legendreMovingNormal unitOuterNormal θ = unitTangent θ := by
  rw [legendreMovingNormal_def, rot90_unitOuterNormal]

/-- The first Legendre curvature of `unitOuterNormal` is identically `1`. -/
theorem legendreCurvatureL_unitOuterNormal (θ : ℝ) :
    legendreCurvatureL unitOuterNormal θ = 1 := by
  rw [legendreCurvatureL_def, (hasDerivAt_unitOuterNormal θ).deriv,
    legendreMovingNormal_unitOuterNormal, inner_unitTangent_unitTangent, sub_self, Real.cos_zero]

/-- Skew-adjointness of `rot90` with respect to the Euclidean inner product. -/
theorem inner_rot90_left (u v : ℝ²) : ⟪rot90 u, v⟫_ℝ = -⟪u, rot90 v⟫_ℝ := by
  rw [inner_eq_coord, inner_eq_coord, rot90_apply_zero, rot90_apply_one, rot90_apply_zero,
    rot90_apply_one]; ring

/-- Parseval identity in the orthonormal frame `(ν, rot90 ν)` for any unit vector `ν`. -/
theorem norm_sq_eq_inner_sq_add_inner_rot90_sq {ν : ℝ²} (hν : ‖ν‖ = 1) (v : ℝ²) :
    ‖v‖ ^ 2 = ⟪v, ν⟫_ℝ ^ 2 + ⟪v, rot90 ν⟫_ℝ ^ 2 := by
  have hsq : ν 0 ^ 2 + ν 1 ^ 2 = 1 := by rw [← norm_sq_eq_coord, hν, one_pow]
  rw [norm_sq_eq_coord, inner_eq_coord, inner_eq_coord, rot90_apply_zero, rot90_apply_one]
  linear_combination -(v 0 ^ 2 + v 1 ^ 2) * hsq

/-- Characterization of whole-line Legendre curves `IsLegendreCurveOn γ ν Set.univ`. -/
theorem isLegendreCurveOn_univ_iff {γ ν : ℝ → ℝ²} :
    IsLegendreCurveOn γ ν Set.univ ↔
      ContDiff ℝ ∞ γ ∧ ContDiff ℝ ∞ ν ∧ (∀ θ, ‖ν θ‖ = 1) ∧ ∀ θ, ⟪deriv γ θ, ν θ⟫_ℝ = 0 := by
  rw [isLegendreCurveOn_def, contDiffOn_univ, contDiffOn_univ]
  simp only [Set.mem_univ, forall_true_left, derivWithin_univ]

/-- Smoothness (`C^∞`) of the base curve `γ` of a whole-line Legendre curve. -/
theorem IsLegendreCurveOn.contDiff_curve_univ {γ ν : ℝ → ℝ²}
    (h : IsLegendreCurveOn γ ν Set.univ) : ContDiff ℝ ∞ γ :=
  (isLegendreCurveOn_univ_iff.mp h).1

/-- Smoothness (`C^∞`) of the normal field `ν` of a whole-line Legendre curve. -/
theorem IsLegendreCurveOn.contDiff_normal_univ {γ ν : ℝ → ℝ²}
    (h : IsLegendreCurveOn γ ν Set.univ) : ContDiff ℝ ∞ ν :=
  (isLegendreCurveOn_univ_iff.mp h).2.1

/-- Smoothness (`C^∞`) of `legendreMovingNormal ν` for a whole-line Legendre curve. -/
theorem IsLegendreCurveOn.contDiff_legendreMovingNormal_univ {γ ν : ℝ → ℝ²}
    (h : IsLegendreCurveOn γ ν Set.univ) : ContDiff ℝ ∞ (legendreMovingNormal ν) :=
  contDiffOn_univ.mp (contDiffOn_rot90 h.contDiffOn_normal)

private lemma univ_real_nontrivial : (Set.univ : Set ℝ).Nontrivial :=
  ⟨0, Set.mem_univ _, 1, Set.mem_univ _, zero_ne_one⟩

/-- Smoothness (`C^∞`) of `legendreCurvatureL ν` for a whole-line Legendre curve. -/
theorem IsLegendreCurveOn.contDiff_legendreCurvatureL_univ {γ ν : ℝ → ℝ²}
    (h : IsLegendreCurveOn γ ν Set.univ) : ContDiff ℝ ∞ (legendreCurvatureL ν) := by
  have hOn := h.contDiffOn_legendreCurvatureLOn convex_univ univ_real_nontrivial
  have heq : legendreCurvatureL ν = legendreCurvatureLOn ν Set.univ := funext fun θ ↦
    (legendreCurvatureLOn_eq_of_mem_interior ν (by simp : θ ∈ interior (Set.univ : Set ℝ))).symm
  rw [heq]; exact contDiffOn_univ.mp hOn

/-- Smoothness (`C^∞`) of `legendreCurvatureBeta γ ν` for a whole-line Legendre curve. -/
theorem IsLegendreCurveOn.contDiff_legendreCurvatureBeta_univ {γ ν : ℝ → ℝ²}
    (h : IsLegendreCurveOn γ ν Set.univ) : ContDiff ℝ ∞ (legendreCurvatureBeta γ ν) := by
  have hOn := h.contDiffOn_legendreCurvatureBetaOn convex_univ univ_real_nontrivial
  have heq : legendreCurvatureBeta γ ν = legendreCurvatureBetaOn γ ν Set.univ := funext fun θ ↦
    (legendreCurvatureBetaOn_eq_of_mem_interior γ ν
      (by simp : θ ∈ interior (Set.univ : Set ℝ))).symm
  rw [heq]; exact contDiffOn_univ.mp hOn

/-- First whole-line Frenet equation: `ν'(θ) = ℓ(θ) • μ(θ)`. -/
theorem IsLegendreCurveOn.deriv_normal_univ {γ ν : ℝ → ℝ²}
    (h : IsLegendreCurveOn γ ν Set.univ) (θ : ℝ) :
    deriv ν θ = legendreCurvatureL ν θ • legendreMovingNormal ν θ := by
  have h1 := h.derivWithin_normal_eq convex_univ univ_real_nontrivial (Set.mem_univ θ)
  rw [derivWithin_univ,
    legendreCurvatureLOn_eq_of_mem_interior ν (by simp : θ ∈ interior (Set.univ : Set ℝ))] at h1
  exact h1

/-- Second whole-line Frenet equation: `μ'(θ) = -ℓ(θ) • ν(θ)`. -/
theorem IsLegendreCurveOn.deriv_movingNormal_univ {γ ν : ℝ → ℝ²}
    (h : IsLegendreCurveOn γ ν Set.univ) (θ : ℝ) :
    deriv (legendreMovingNormal ν) θ = -legendreCurvatureL ν θ • ν θ := by
  have h1 := h.derivWithin_movingNormal_eq convex_univ univ_real_nontrivial (Set.mem_univ θ)
  rw [derivWithin_univ,
    legendreCurvatureLOn_eq_of_mem_interior ν (by simp : θ ∈ interior (Set.univ : Set ℝ))] at h1
  exact h1

/-- Whole-line velocity representation along the moving normal: `γ'(θ) = β(θ) • μ(θ)`. -/
theorem IsLegendreCurveOn.deriv_curve_univ {γ ν : ℝ → ℝ²}
    (h : IsLegendreCurveOn γ ν Set.univ) (θ : ℝ) :
    deriv γ θ = legendreCurvatureBeta γ ν θ • legendreMovingNormal ν θ := by
  have h1 := h.derivWithin_curve_eq (Set.mem_univ θ)
  rw [derivWithin_univ,
    legendreCurvatureBetaOn_eq_of_mem_interior γ ν
      (by simp : θ ∈ interior (Set.univ : Set ℝ))] at h1
  exact h1

/-- Chain-rule transformation of `legendreCurvatureL` under reparametrization. -/
theorem legendreCurvatureL_comp {ν : ℝ → ℝ²} {φ : ℝ → ℝ} {θ : ℝ}
    (hν : DifferentiableAt ℝ ν (φ θ)) (hφ : DifferentiableAt ℝ φ θ) :
    legendreCurvatureL (ν ∘ φ) θ = deriv φ θ * legendreCurvatureL ν (φ θ) := by
  rw [legendreCurvatureL_def, deriv.scomp θ hν hφ, legendreMovingNormal_def, Function.comp_apply,
    ← legendreMovingNormal_def, real_inner_smul_left, ← legendreCurvatureL_def]

/-- Chain-rule transformation of `legendreCurvatureBeta` under reparametrization. -/
theorem legendreCurvatureBeta_comp {γ ν : ℝ → ℝ²} {φ : ℝ → ℝ} {θ : ℝ}
    (hγ : DifferentiableAt ℝ γ (φ θ)) (hφ : DifferentiableAt ℝ φ θ) :
    legendreCurvatureBeta (γ ∘ φ) (ν ∘ φ) θ = deriv φ θ * legendreCurvatureBeta γ ν (φ θ) := by
  rw [legendreCurvatureBeta_def, deriv.scomp θ hγ hφ, legendreMovingNormal_def, Function.comp_apply,
    ← legendreMovingNormal_def, real_inner_smul_left, ← legendreCurvatureBeta_def]

/-- Negating `γ` negates `legendreCurvatureBeta`. -/
theorem legendreCurvatureBeta_neg (γ ν : ℝ → ℝ²) (θ : ℝ) :
    legendreCurvatureBeta (-γ) ν θ = -legendreCurvatureBeta γ ν θ := by
  rw [legendreCurvatureBeta_def, deriv.neg, inner_neg_left, ← legendreCurvatureBeta_def]

/-- Translating `γ` by `+z₀` preserves `legendreCurvatureBeta`. -/
theorem legendreCurvatureBeta_add_const (γ ν : ℝ → ℝ²) (z₀ : ℝ²) (θ : ℝ) :
    legendreCurvatureBeta (fun s ↦ γ s + z₀) ν θ = legendreCurvatureBeta γ ν θ := by
  rw [legendreCurvatureBeta_def, deriv_add_const, ← legendreCurvatureBeta_def]

/-- Translating `γ` by `-z₀` preserves `legendreCurvatureBeta`. -/
theorem legendreCurvatureBeta_sub_const (γ ν : ℝ → ℝ²) (z₀ : ℝ²) (θ : ℝ) :
    legendreCurvatureBeta (fun s ↦ γ s - z₀) ν θ = legendreCurvatureBeta γ ν θ := by
  rw [legendreCurvatureBeta_def, deriv_sub_const, ← legendreCurvatureBeta_def]

end PlanarFrameBridge

/-! ### 2. `ℓ`-convex Legendre curves and unit-`ℓ` gauge normalization -/

section EllConvex

/-- A whole-line Legendre curve `(γ, ν)` on `ℝ` is an **ℓ-convex Legendre curve** if its first
Legendre curvature satisfies `legendreCurvatureL ν θ > 0` for all `θ ∈ ℝ`. -/
def IsEllConvexLegendreCurve (γ ν : ℝ → ℝ²) : Prop :=
  IsLegendreCurveOn γ ν Set.univ ∧ ∀ θ, 0 < legendreCurvatureL ν θ

/-- Definitional characterization of `Geometry.IsEllConvexLegendreCurve`. -/
theorem isEllConvexLegendreCurve_def (γ ν : ℝ → ℝ²) :
    IsEllConvexLegendreCurve γ ν ↔
      IsLegendreCurveOn γ ν Set.univ ∧ ∀ θ, 0 < legendreCurvatureL ν θ :=
  Iff.rfl

/-- Characterization of `Geometry.IsEllConvexLegendreCurve`. -/
theorem isEllConvexLegendreCurve_iff {γ ν : ℝ → ℝ²} :
    IsEllConvexLegendreCurve γ ν ↔
      IsLegendreCurveOn γ ν Set.univ ∧ ∀ θ, 0 < legendreCurvatureL ν θ :=
  isEllConvexLegendreCurve_def γ ν

/-- Orientation-preserving smooth reparametrization (`φ' > 0`) preserves `ℓ`-convexity. -/
theorem IsEllConvexLegendreCurve.comp_of_deriv_pos {γ ν : ℝ → ℝ²}
    (hC : IsEllConvexLegendreCurve γ ν) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφ' : ∀ θ, 0 < deriv φ θ) : IsEllConvexLegendreCurve (γ ∘ φ) (ν ∘ φ) := by
  have hcomp := (hC.1.comp uniqueDiffOn_univ hφ.contDiffOn (Set.mapsTo_univ φ Set.univ)).1
  refine ⟨hcomp, fun θ ↦ ?_⟩
  rw [legendreCurvatureL_comp ((contDiff_infty_iff_deriv.mp hC.1.contDiff_normal_univ).1 (φ θ))
    ((contDiff_infty_iff_deriv.mp hφ).1 θ)]
  exact mul_pos (hφ' θ) (hC.2 (φ θ))

/-- Unit-`ℓ` gauge normalization when `φ'(θ) = (ℓ_ν(φ(θ)))⁻¹` along an `ℓ`-convex curve. -/
theorem IsEllConvexLegendreCurve.legendreCurvatureL_comp_eq_one_of_deriv_eq_inv {γ ν : ℝ → ℝ²}
    (hC : IsEllConvexLegendreCurve γ ν) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφ' : ∀ θ, deriv φ θ = (legendreCurvatureL ν (φ θ))⁻¹) :
    IsEllConvexLegendreCurve (γ ∘ φ) (ν ∘ φ) ∧ ∀ θ, legendreCurvatureL (ν ∘ φ) θ = 1 := by
  have hpos : ∀ θ, 0 < deriv φ θ := fun θ ↦ by rw [hφ' θ]; exact inv_pos.mpr (hC.2 (φ θ))
  refine ⟨hC.comp_of_deriv_pos hφ hpos, fun θ ↦ ?_⟩
  rw [legendreCurvatureL_comp ((contDiff_infty_iff_deriv.mp hC.1.contDiff_normal_univ).1 (φ θ))
    ((contDiff_infty_iff_deriv.mp hφ).1 θ), hφ' θ, inv_mul_cancel₀ (hC.2 (φ θ)).ne']

end EllConvex

/-! ### 3. Closed unit-normal Legendre curves, support function bijection, and closure criterion -/

section SupportFunctionBijection

/-- A planar curve `γ` is a **closed unit-normal Legendre curve** if `(γ, unitOuterNormal)` is a
whole-line Legendre curve on `ℝ` and `γ` is `2π`-periodic. -/
def IsClosedUnitLegendreCurve (γ : ℝ → ℝ²) : Prop :=
  IsLegendreCurveOn γ unitOuterNormal Set.univ ∧ Function.Periodic γ (2 * Real.pi)

/-- Definitional characterization of `Geometry.IsClosedUnitLegendreCurve`. -/
theorem isClosedUnitLegendreCurve_def (γ : ℝ → ℝ²) :
    IsClosedUnitLegendreCurve γ ↔
      IsLegendreCurveOn γ unitOuterNormal Set.univ ∧ Function.Periodic γ (2 * Real.pi) :=
  Iff.rfl

/-- Characterization of `Geometry.IsClosedUnitLegendreCurve`. -/
theorem isClosedUnitLegendreCurve_iff {γ : ℝ → ℝ²} :
    IsClosedUnitLegendreCurve γ ↔
      IsLegendreCurveOn γ unitOuterNormal Set.univ ∧ Function.Periodic γ (2 * Real.pi) :=
  isClosedUnitLegendreCurve_def γ

/-- Smoothness (`C^∞`) of a closed unit-normal Legendre curve. -/
theorem IsClosedUnitLegendreCurve.contDiff {γ : ℝ → ℝ²} (hγ : IsClosedUnitLegendreCurve γ) :
    ContDiff ℝ ∞ γ :=
  hγ.1.contDiff_curve_univ

/-- `2π`-periodicity of a closed unit-normal Legendre curve. -/
theorem IsClosedUnitLegendreCurve.periodic {γ : ℝ → ℝ²} (hγ : IsClosedUnitLegendreCurve γ) :
    Function.Periodic γ (2 * Real.pi) :=
  hγ.2

/-- Underlying whole-line Legendre curve `(γ, unitOuterNormal)` on `Set.univ`. -/
theorem IsClosedUnitLegendreCurve.isLegendreCurveOn_univ {γ : ℝ → ℝ²}
    (hγ : IsClosedUnitLegendreCurve γ) : IsLegendreCurveOn γ unitOuterNormal Set.univ :=
  hγ.1

/-- Every closed unit-normal Legendre curve is `ℓ`-convex with `ℓ ≡ 1`. -/
theorem IsClosedUnitLegendreCurve.isEllConvexLegendreCurve {γ : ℝ → ℝ²}
    (hγ : IsClosedUnitLegendreCurve γ) : IsEllConvexLegendreCurve γ unitOuterNormal :=
  isEllConvexLegendreCurve_iff.mpr
    ⟨hγ.1, fun θ ↦ by rw [legendreCurvatureL_unitOuterNormal]; norm_num⟩

/-- Negating a closed unit-normal Legendre curve preserves `IsClosedUnitLegendreCurve`. -/
theorem IsClosedUnitLegendreCurve.neg {γ : ℝ → ℝ²} (hγ : IsClosedUnitLegendreCurve γ) :
    IsClosedUnitLegendreCurve (-γ) := by
  refine ⟨isLegendreCurveOn_univ_iff.mpr ⟨hγ.contDiff.neg, contDiff_unitOuterNormal,
    norm_unitOuterNormal, fun θ ↦ ?_⟩, fun θ ↦ by simp [hγ.periodic θ]⟩
  rw [deriv.neg, inner_neg_left, (isLegendreCurveOn_univ_iff.mp hγ.1).2.2.2 θ, neg_zero]

/-- Adding a constant vector preserves `IsClosedUnitLegendreCurve`. -/
theorem IsClosedUnitLegendreCurve.add_const {γ : ℝ → ℝ²} (hγ : IsClosedUnitLegendreCurve γ)
    (z₀ : ℝ²) : IsClosedUnitLegendreCurve (fun θ ↦ γ θ + z₀) := by
  refine ⟨isLegendreCurveOn_univ_iff.mpr ⟨hγ.contDiff.add contDiff_const,
    contDiff_unitOuterNormal, norm_unitOuterNormal, fun θ ↦ ?_⟩,
    fun θ ↦ by simp [hγ.periodic θ]⟩
  rw [deriv_add_const, (isLegendreCurveOn_univ_iff.mp hγ.1).2.2.2 θ]

/-- Subtracting a constant vector preserves `IsClosedUnitLegendreCurve`. -/
theorem IsClosedUnitLegendreCurve.sub_const {γ : ℝ → ℝ²} (hγ : IsClosedUnitLegendreCurve γ)
    (z₀ : ℝ²) : IsClosedUnitLegendreCurve (fun θ ↦ γ θ - z₀) := by
  refine ⟨isLegendreCurveOn_univ_iff.mpr ⟨hγ.contDiff.sub contDiff_const,
    contDiff_unitOuterNormal, norm_unitOuterNormal, fun θ ↦ ?_⟩,
    fun θ ↦ by simp [hγ.periodic θ]⟩
  rw [deriv_sub_const, (isLegendreCurveOn_univ_iff.mp hγ.1).2.2.2 θ]

/-- Support function `p_γ(θ) = ⟪γ(θ), unitOuterNormal θ⟫_ℝ` of a planar curve `γ`. -/
noncomputable def legendreSupportFun (γ : ℝ → ℝ²) (θ : ℝ) : ℝ := ⟪γ θ, unitOuterNormal θ⟫_ℝ

/-- Definitional unfolding of `Geometry.legendreSupportFun`. -/
theorem legendreSupportFun_def (γ : ℝ → ℝ²) (θ : ℝ) :
    legendreSupportFun γ θ = ⟪γ θ, unitOuterNormal θ⟫_ℝ := by rfl

/-- Pointwise evaluation formula for `Geometry.legendreSupportFun`. -/
theorem legendreSupportFun_apply (γ : ℝ → ℝ²) (θ : ℝ) :
    legendreSupportFun γ θ = ⟪γ θ, unitOuterNormal θ⟫_ℝ :=
  legendreSupportFun_def γ θ

/-- Negating `γ` negates `legendreSupportFun γ`. -/
@[simp, grind =] theorem legendreSupportFun_neg (γ : ℝ → ℝ²) (θ : ℝ) :
    legendreSupportFun (-γ) θ = -legendreSupportFun γ θ := by
  rw [legendreSupportFun_def, Pi.neg_apply, inner_neg_left, ← legendreSupportFun_def]

/-- Envelope curve `Γ_p(θ) = p(θ) • unitOuterNormal θ + p'(θ) • unitTangent θ` of a support
function `p : ℝ → ℝ`. -/
noncomputable def curveOfSupportFun (p : ℝ → ℝ) (θ : ℝ) : ℝ² :=
  p θ • unitOuterNormal θ + deriv p θ • unitTangent θ

/-- Definitional unfolding of `Geometry.curveOfSupportFun`. -/
theorem curveOfSupportFun_def (p : ℝ → ℝ) (θ : ℝ) :
    curveOfSupportFun p θ = p θ • unitOuterNormal θ + deriv p θ • unitTangent θ := by rfl

/-- Taking `legendreSupportFun` of `curveOfSupportFun p` recovers `p`. -/
@[simp, grind =] theorem legendreSupportFun_curveOfSupportFun (p : ℝ → ℝ) :
    legendreSupportFun (curveOfSupportFun p) = p := by
  funext θ
  rw [legendreSupportFun_def, curveOfSupportFun_def, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, inner_unitOuterNormal_unitOuterNormal,
    inner_unitTangent_unitOuterNormal, sub_self, Real.cos_zero, Real.sin_zero]
  ring

/-- The support function of a closed unit-normal Legendre curve is `C^∞` smooth. -/
theorem contDiff_legendreSupportFun {γ : ℝ → ℝ²} (hγ : IsClosedUnitLegendreCurve γ) :
    ContDiff ℝ ∞ (legendreSupportFun γ) :=
  hγ.contDiff.inner ℝ contDiff_unitOuterNormal

/-- The support function of a closed unit-normal Legendre curve is `2π`-periodic. -/
theorem periodic_legendreSupportFun {γ : ℝ → ℝ²} (hγ : IsClosedUnitLegendreCurve γ) :
    Function.Periodic (legendreSupportFun γ) (2 * Real.pi) := fun θ ↦ by
  rw [legendreSupportFun_def, hγ.periodic θ, periodic_unitOuterNormal θ, ← legendreSupportFun_def]

/-- Pointwise `HasDerivAt` formula `p_γ'(θ) = ⟪γ θ, unitTangent θ⟫_ℝ` along a closed unit-normal
Legendre curve. -/
theorem hasDerivAt_legendreSupportFun {γ : ℝ → ℝ²} (hγ : IsClosedUnitLegendreCurve γ) (θ : ℝ) :
    HasDerivAt (legendreSupportFun γ) ⟪γ θ, unitTangent θ⟫_ℝ θ := by
  have hd :=
    ((contDiff_infty_iff_deriv.mp hγ.contDiff).1 θ).hasDerivAt.inner ℝ
      (hasDerivAt_unitOuterNormal θ)
  rwa [(isLegendreCurveOn_univ_iff.mp hγ.1).2.2.2 θ, add_zero] at hd

/-- Derivative of `legendreSupportFun γ` is `⟪γ(θ), unitTangent θ⟫_ℝ`. -/
theorem deriv_legendreSupportFun {γ : ℝ → ℝ²} (hγ : IsClosedUnitLegendreCurve γ) (θ : ℝ) :
    deriv (legendreSupportFun γ) θ = ⟪γ θ, unitTangent θ⟫_ℝ :=
  (hasDerivAt_legendreSupportFun hγ θ).deriv

/-- Reconstructing a closed unit-normal Legendre curve from its support function recovers `γ`. -/
theorem curveOfSupportFun_legendreSupportFun {γ : ℝ → ℝ²} (hγ : IsClosedUnitLegendreCurve γ) :
    curveOfSupportFun (legendreSupportFun γ) = γ := by
  funext θ
  rw [curveOfSupportFun_def, legendreSupportFun_def, deriv_legendreSupportFun hγ θ,
    ← rot90_unitOuterNormal]
  exact (eq_inner_smul_add_rot90 (norm_unitOuterNormal θ) (γ θ)).symm

/-- Curvature formula `β(θ) = p(θ) + p''(θ)` for a closed unit-normal Legendre curve. -/
theorem legendreCurvatureBeta_eq_supportFun_add_deriv_deriv {γ : ℝ → ℝ²}
    (hγ : IsClosedUnitLegendreCurve γ) (θ : ℝ) :
    legendreCurvatureBeta γ unitOuterNormal θ =
      legendreSupportFun γ θ + deriv (deriv (legendreSupportFun γ)) θ := by
  have hd2 : HasDerivAt (deriv (legendreSupportFun γ))
      (⟪γ θ, -unitOuterNormal θ⟫_ℝ + ⟪deriv γ θ, unitTangent θ⟫_ℝ) θ := by
    rw [show deriv (legendreSupportFun γ) = fun s ↦ ⟪γ s, unitTangent s⟫_ℝ from
      funext (deriv_legendreSupportFun hγ)]
    exact ((contDiff_infty_iff_deriv.mp hγ.contDiff).1 θ).hasDerivAt.inner ℝ
      (hasDerivAt_unitTangent θ)
  rw [hd2.deriv, inner_neg_right, ← legendreSupportFun_def, legendreCurvatureBeta_def,
    legendreMovingNormal_unitOuterNormal]
  ring

/-- Pointwise `HasDerivAt` formula for `curveOfSupportFun p` when `p` is `C^∞` smooth. -/
theorem hasDerivAt_curveOfSupportFun {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (θ : ℝ) :
    HasDerivAt (curveOfSupportFun p) ((p θ + deriv (deriv p) θ) • unitTangent θ) θ := by
  obtain ⟨hdp, hp'⟩ := contDiff_infty_iff_deriv.mp hp
  obtain ⟨hdp', _⟩ := contDiff_infty_iff_deriv.mp hp'
  change HasDerivAt (fun s ↦ p s • unitOuterNormal s + deriv p s • unitTangent s) _ θ
  refine (((hdp θ).hasDerivAt.smul (hasDerivAt_unitOuterNormal θ)).add
    ((hdp' θ).hasDerivAt.smul (hasDerivAt_unitTangent θ))).congr_deriv ?_
  rw [smul_neg, add_smul]; abel

/-- Velocity formula `Γ_p'(θ) = (p(θ) + p''(θ)) • unitTangent θ` for a smooth support function
`p`. -/
theorem deriv_curveOfSupportFun {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (θ : ℝ) :
    deriv (curveOfSupportFun p) θ = (p θ + deriv (deriv p) θ) • unitTangent θ :=
  (hasDerivAt_curveOfSupportFun hp θ).deriv

/-- Second Legendre curvature of `curveOfSupportFun p` equals `p + p''`. -/
@[simp] theorem legendreCurvatureBeta_curveOfSupportFun {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p)
    (θ : ℝ) :
    legendreCurvatureBeta (curveOfSupportFun p) unitOuterNormal θ = p θ + deriv (deriv p) θ := by
  rw [legendreCurvatureBeta_def, deriv_curveOfSupportFun hp θ, legendreMovingNormal_unitOuterNormal,
    real_inner_smul_left, inner_unitTangent_unitTangent, sub_self, Real.cos_zero, mul_one]

/-- If `p` is `C^∞` smooth and `2π`-periodic, `curveOfSupportFun p` is a closed unit-normal
Legendre curve. -/
theorem isClosedUnitLegendreCurve_curveOfSupportFun {p : ℝ → ℝ}
    (hp : ContDiff ℝ ∞ p) (hper : Function.Periodic p (2 * Real.pi)) :
    IsClosedUnitLegendreCurve (curveOfSupportFun p) := by
  refine ⟨isLegendreCurveOn_univ_iff.mpr ⟨(hp.smul contDiff_unitOuterNormal).add
      ((contDiff_infty_iff_deriv.mp hp).2.smul contDiff_unitTangent),
    contDiff_unitOuterNormal, norm_unitOuterNormal, fun θ ↦ ?_⟩, fun θ ↦ ?_⟩
  · rw [deriv_curveOfSupportFun hp θ, real_inner_smul_left, inner_unitTangent_unitOuterNormal,
      sub_self, Real.sin_zero, mul_zero]
  · rw [curveOfSupportFun_def, hper θ, hper.deriv θ, periodic_unitOuterNormal θ,
      periodic_unitTangent θ, ← curveOfSupportFun_def]

private lemma integral_add_deriv_deriv_mul_cos_sin_eq_zero {p : ℝ → ℝ}
    (hp : ContDiff ℝ ∞ p) (hper : Function.Periodic p (2 * Real.pi)) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), (p θ + deriv (deriv p) θ) * Real.cos θ = 0) ∧
      (∫ θ in (0 : ℝ)..(2 * Real.pi), (p θ + deriv (deriv p) θ) * Real.sin θ = 0) := by
  obtain ⟨hdp, hp'⟩ := contDiff_infty_iff_deriv.mp hp
  obtain ⟨hdp', hp''⟩ := contDiff_infty_iff_deriv.mp hp'
  refine ⟨?_, ?_⟩
  · rw [integral_two_pi_eq_sub (fun θ ↦ deriv p θ * Real.cos θ + p θ * Real.sin θ)
      (fun θ ↦ (p θ + deriv (deriv p) θ) * Real.cos θ)
      (fun θ ↦ (((hdp' θ).hasDerivAt.mul (Real.hasDerivAt_cos θ)).add
        ((hdp θ).hasDerivAt.mul (Real.hasDerivAt_sin θ))).congr_deriv (by ring))
      ((hp.continuous.add hp''.continuous).mul Real.continuous_cos),
      show (2 * Real.pi : ℝ) = 0 + 2 * Real.pi by ring, hper 0, hper.deriv 0,
      Real.cos_add_two_pi, Real.sin_add_two_pi, sub_self]
  · rw [integral_two_pi_eq_sub (fun θ ↦ deriv p θ * Real.sin θ - p θ * Real.cos θ)
      (fun θ ↦ (p θ + deriv (deriv p) θ) * Real.sin θ)
      (fun θ ↦ (((hdp' θ).hasDerivAt.mul (Real.hasDerivAt_sin θ)).sub
        ((hdp θ).hasDerivAt.mul (Real.hasDerivAt_cos θ))).congr_deriv (by ring))
      ((hp.continuous.add hp''.continuous).mul Real.continuous_sin),
      show (2 * Real.pi : ℝ) = 0 + 2 * Real.pi by ring, hper 0, hper.deriv 0,
      Real.cos_add_two_pi, Real.sin_add_two_pi, sub_self]

/-- First-harmonic orthogonality of `legendreCurvatureBeta γ unitOuterNormal` for closed
unit-normal Legendre curves. -/
theorem integral_legendreCurvatureBeta_mul_cos_sin_eq_zero {γ : ℝ → ℝ²}
    (hγ : IsClosedUnitLegendreCurve γ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
        legendreCurvatureBeta γ unitOuterNormal θ * Real.cos θ = 0) ∧
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        legendreCurvatureBeta γ unitOuterNormal θ * Real.sin θ = 0) := by
  simp_rw [legendreCurvatureBeta_eq_supportFun_add_deriv_deriv hγ]
  exact integral_add_deriv_deriv_mul_cos_sin_eq_zero
    (contDiff_legendreSupportFun hγ) (periodic_legendreSupportFun hγ)

private lemma hasDerivAt_integral_zero {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (θ : ℝ) :
    HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, f s) (f θ) θ :=
  intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable 0 θ)
    (hf.continuous.stronglyMeasurableAtFilter volume (𝓝 θ)) hf.continuous.continuousAt

private lemma contDiff_integral_zero {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun u ↦ ∫ s in (0 : ℝ)..u, f s) := by
  refine contDiff_infty_iff_deriv.mpr
    ⟨fun θ ↦ (hasDerivAt_integral_zero hf θ).differentiableAt, ?_⟩
  rwa [show deriv (fun u ↦ ∫ s in (0 : ℝ)..u, f s) = f from
    funext fun θ ↦ (hasDerivAt_integral_zero hf θ).deriv]

private lemma periodic_integral_zero_of_integral_eq_zero {f : ℝ → ℝ} (hf : Continuous f)
    (hper : Function.Periodic f (2 * Real.pi)) (h0 : ∫ s in (0 : ℝ)..(2 * Real.pi), f s = 0) :
    Function.Periodic (fun u ↦ ∫ s in (0 : ℝ)..u, f s) (2 * Real.pi) := fun θ ↦ by
  dsimp only
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 (2 * Real.pi))
      (hf.intervalIntegrable (2 * Real.pi) (θ + 2 * Real.pi)), h0, zero_add]
  have hshift : (∫ x in (0 : ℝ)..θ, f (x + 2 * Real.pi)) =
      ∫ x in (0 + 2 * Real.pi)..(θ + 2 * Real.pi), f x :=
    intervalIntegral.integral_comp_add_right f (2 * Real.pi)
  rw [zero_add] at hshift; rw [← hshift]; exact intervalIntegral.integral_congr fun u _ ↦ hper u

/-- **Closure criterion for periodic support functions.** A `C^∞` smooth `2π`-periodic function
`β : ℝ → ℝ` is of the form `p + p''` for a `C^∞` smooth `2π`-periodic support function `p` if and
only if `β` is orthogonal to `cos` and `sin` on `[0, 2π]`. -/
theorem exists_periodic_supportFun_iff_integral_cos_sin_eq_zero {β : ℝ → ℝ}
    (hβ : ContDiff ℝ ∞ β) (hper : Function.Periodic β (2 * Real.pi)) :
    (∃ p : ℝ → ℝ, ContDiff ℝ ∞ p ∧ Function.Periodic p (2 * Real.pi) ∧
      ∀ θ, p θ + deriv (deriv p) θ = β θ) ↔
      (∫ θ in (0 : ℝ)..(2 * Real.pi), β θ * Real.cos θ = 0) ∧
        (∫ θ in (0 : ℝ)..(2 * Real.pi), β θ * Real.sin θ = 0) := by
  refine ⟨fun ⟨p, hp, hp_per, hp_eq⟩ ↦ ?_, fun ⟨hcos, hsin⟩ ↦ ?_⟩
  · simp_rw [← hp_eq]; exact integral_add_deriv_deriv_mul_cos_sin_eq_zero hp hp_per
  · let fc : ℝ → ℝ := fun s ↦ β s * Real.cos s; let fs : ℝ → ℝ := fun s ↦ β s * Real.sin s
    have hfc : ContDiff ℝ ∞ fc := hβ.mul Real.contDiff_cos
    have hfs : ContDiff ℝ ∞ fs := hβ.mul Real.contDiff_sin
    let C : ℝ → ℝ := fun θ ↦ ∫ s in (0 : ℝ)..θ, fc s
    let S : ℝ → ℝ := fun θ ↦ ∫ s in (0 : ℝ)..θ, fs s
    let q : ℝ → ℝ := fun θ ↦ Real.sin θ * C θ - Real.cos θ * S θ
    have hq_smooth : ContDiff ℝ ∞ q := (Real.contDiff_sin.mul (contDiff_integral_zero hfc)).sub
      (Real.contDiff_cos.mul (contDiff_integral_zero hfs))
    have hC_per : Function.Periodic C (2 * Real.pi) := periodic_integral_zero_of_integral_eq_zero
      hfc.continuous (fun s ↦ by simp [fc, hper s, Real.cos_add_two_pi]) hcos
    have hS_per : Function.Periodic S (2 * Real.pi) := periodic_integral_zero_of_integral_eq_zero
      hfs.continuous (fun s ↦ by simp [fs, hper s, Real.sin_add_two_pi]) hsin
    have hq_per : Function.Periodic q (2 * Real.pi) := fun θ ↦ by
      simp only [q, hC_per θ, hS_per θ, Real.sin_add_two_pi, Real.cos_add_two_pi]
    have hq_d1 : deriv q = fun θ ↦ Real.cos θ * C θ + Real.sin θ * S θ := funext fun θ ↦ by
      have hd := ((Real.hasDerivAt_sin θ).mul (hasDerivAt_integral_zero hfc θ)).sub
        ((Real.hasDerivAt_cos θ).mul (hasDerivAt_integral_zero hfs θ))
      rw [deriv_eq_of_eq hd (fun s ↦ by simp [q, C, S])]; dsimp only [C, S, fc, fs]; ring
    have hq_d2 : ∀ θ, deriv (deriv q) θ = -q θ + β θ := fun θ ↦ by
      rw [hq_d1]
      have hd := ((Real.hasDerivAt_cos θ).mul (hasDerivAt_integral_zero hfc θ)).add
        ((Real.hasDerivAt_sin θ).mul (hasDerivAt_integral_zero hfs θ))
      rw [deriv_eq_of_eq hd (fun s ↦ by simp [C, S])]; dsimp only [q, C, S, fc, fs]
      linear_combination β θ * Real.cos_sq_add_sin_sq θ
    exact ⟨q, hq_smooth, hq_per, fun θ ↦ by rw [hq_d2 θ]; ring⟩

/-- Geometric closure criterion characterizing `legendreCurvatureBeta` of closed unit-normal
Legendre curves. -/
theorem exists_isClosedUnitLegendreCurve_with_legendreCurvatureBeta_iff {β : ℝ → ℝ}
    (hβ : ContDiff ℝ ∞ β) (hper : Function.Periodic β (2 * Real.pi)) :
    (∃ γ, IsClosedUnitLegendreCurve γ ∧ legendreCurvatureBeta γ unitOuterNormal = β) ↔
      (∫ θ in (0 : ℝ)..(2 * Real.pi), β θ * Real.cos θ = 0) ∧
        (∫ θ in (0 : ℝ)..(2 * Real.pi), β θ * Real.sin θ = 0) := by
  rw [← exists_periodic_supportFun_iff_integral_cos_sin_eq_zero hβ hper]
  exact ⟨fun ⟨γ, hγ, h⟩ ↦ ⟨legendreSupportFun γ, contDiff_legendreSupportFun hγ,
      periodic_legendreSupportFun hγ,
      fun θ ↦ h ▸ (legendreCurvatureBeta_eq_supportFun_add_deriv_deriv hγ θ).symm⟩,
    fun ⟨p, hp, hp_per, hp_eq⟩ ↦ ⟨curveOfSupportFun p,
      isClosedUnitLegendreCurve_curveOfSupportFun hp hp_per,
      funext fun θ ↦ by rw [legendreCurvatureBeta_curveOfSupportFun hp θ, hp_eq θ]⟩⟩

end SupportFunctionBijection

/-! ### 4. Algebraic length, algebraic area, Steiner point, and Fourier Parseval formulas -/

section LengthAreaFourier

/-- **Algebraic length** `L(γ, ν) = ∫_0^{2π} β(θ) dθ` of a Legendre curve on `[0, 2π]`. -/
noncomputable def algebraicLength (γ ν : ℝ → ℝ²) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta γ ν θ

/-- Definitional unfolding of `Geometry.algebraicLength`. -/
theorem algebraicLength_def (γ ν : ℝ → ℝ²) :
    algebraicLength γ ν = ∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta γ ν θ := by rfl

/-- **Algebraic area** `A(γ) = (1 / 2) * ∫_0^{2π} ⟪rot90 (γ θ), γ'(θ)⟫_ℝ dθ` on `[0, 2π]`. -/
noncomputable def algebraicArea (γ : ℝ → ℝ²) : ℝ :=
  (1 / 2) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ⟪rot90 (γ θ), deriv γ θ⟫_ℝ

/-- Definitional unfolding of `Geometry.algebraicArea`. -/
theorem algebraicArea_def (γ : ℝ → ℝ²) : algebraicArea γ =
    (1 / 2) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ⟪rot90 (γ θ), deriv γ θ⟫_ℝ := by rfl

/-- Negating `γ` negates `algebraicLength`. -/
@[simp, grind =] theorem algebraicLength_neg (γ ν : ℝ → ℝ²) :
    algebraicLength (-γ) ν = -algebraicLength γ ν := by
  rw [algebraicLength_def, algebraicLength_def]
  simp_rw [legendreCurvatureBeta_neg, intervalIntegral.integral_neg]

/-- Negating `γ` preserves `algebraicArea`. -/
@[simp, grind =] theorem algebraicArea_neg (γ : ℝ → ℝ²) :
    algebraicArea (-γ) = algebraicArea γ := by
  rw [algebraicArea_def, algebraicArea_def]; congr 1
  exact intervalIntegral.integral_congr fun θ _ ↦ by
    rw [Pi.neg_apply, map_neg, deriv.neg, inner_neg_left, inner_neg_right, neg_neg]

/-- Translating `γ` by `+z₀` preserves `algebraicLength`. -/
@[simp] theorem algebraicLength_add_const (γ ν : ℝ → ℝ²) (z₀ : ℝ²) :
    algebraicLength (fun θ ↦ γ θ + z₀) ν = algebraicLength γ ν := by
  rw [algebraicLength_def, algebraicLength_def]
  simp_rw [legendreCurvatureBeta_add_const]

/-- Translating `γ` by `-z₀` preserves `algebraicLength`. -/
@[simp] theorem algebraicLength_sub_const (γ ν : ℝ → ℝ²) (z₀ : ℝ²) :
    algebraicLength (fun θ ↦ γ θ - z₀) ν = algebraicLength γ ν := by
  rw [algebraicLength_def, algebraicLength_def]
  simp_rw [legendreCurvatureBeta_sub_const]

/-- Subtracting a constant vector from a `2π`-periodic `C^1` curve preserves `algebraicArea`. -/
theorem algebraicArea_sub_const {γ : ℝ → ℝ²} (hγ : ContDiff ℝ 1 γ)
    (hper : Function.Periodic γ (2 * Real.pi)) (z₀ : ℝ²) :
    algebraicArea (fun θ ↦ γ θ - z₀) = algebraicArea γ := by
  obtain ⟨hdγ, hcγ'⟩ := contDiff_one_iff_deriv.mp hγ
  rw [algebraicArea_def, algebraicArea_def]; congr 1
  simp_rw [deriv_sub_const, map_sub, inner_sub_left]
  rw [integral_two_pi_sub (fun θ ↦ ⟪rot90 (γ θ), deriv γ θ⟫_ℝ)
      (fun θ ↦ ⟪rot90 z₀, deriv γ θ⟫_ℝ)
      ((rot90.continuous.comp hγ.continuous).inner hcγ') (continuous_const.inner hcγ'),
    integral_two_pi_eq_sub (fun s ↦ ⟪rot90 z₀, γ s⟫_ℝ)
      (fun θ ↦ ⟪rot90 z₀, deriv γ θ⟫_ℝ)
      (fun θ ↦ by simpa using (hasDerivAt_const θ (rot90 z₀)).inner ℝ (hdγ θ).hasDerivAt)
      (continuous_const.inner hcγ'),
    show (2 * Real.pi : ℝ) = 0 + 2 * Real.pi by ring, hper 0, sub_self, sub_zero]

/-- Invariance of `algebraicLength` under `2π`-equivariant `C^1` reparametrizations. -/
theorem algebraicLength_comp_eq {γ ν : ℝ → ℝ²} (hγ : ContDiff ℝ 1 γ) (hν : Continuous ν)
    (hγ_per : Function.Periodic γ (2 * Real.pi)) (hν_per : Function.Periodic ν (2 * Real.pi))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ_eq : ∀ θ, φ (θ + 2 * Real.pi) = φ θ + 2 * Real.pi) :
    algebraicLength (γ ∘ φ) (ν ∘ φ) = algebraicLength γ ν := by
  obtain ⟨hdγ, hcγ'⟩ := contDiff_one_iff_deriv.mp hγ
  obtain ⟨hdφ, hcφ'⟩ := contDiff_one_iff_deriv.mp hφ
  rw [algebraicLength_def, algebraicLength_def]
  simp_rw [show ∀ θ, legendreCurvatureBeta (γ ∘ φ) (ν ∘ φ) θ =
        (legendreCurvatureBeta γ ν ∘ φ) θ * deriv φ θ from
      fun θ ↦ by rw [legendreCurvatureBeta_comp (hdγ (φ θ)) (hdφ θ), Function.comp_apply, mul_comm]]
  have hβ_per : Function.Periodic (legendreCurvatureBeta γ ν) (2 * Real.pi) := fun θ ↦ by
    rw [legendreCurvatureBeta_def, hγ_per.deriv θ, legendreMovingNormal_def, hν_per θ,
      ← legendreMovingNormal_def, ← legendreCurvatureBeta_def]
  have hβ_cont : Continuous (legendreCurvatureBeta γ ν) := by
    rw [show legendreCurvatureBeta γ ν = fun θ ↦ ⟪deriv γ θ, rot90 (ν θ)⟫_ℝ from
      funext fun θ ↦ by rw [legendreCurvatureBeta_def, legendreMovingNormal_def]]
    exact hcγ'.inner (rot90.continuous.comp hν)
  rw [intervalIntegral.integral_comp_mul_deriv (g := legendreCurvatureBeta γ ν)
      (fun θ _ ↦ (hdφ θ).hasDerivAt) hcφ'.continuousOn hβ_cont,
    show (2 * Real.pi : ℝ) = 0 + 2 * Real.pi by ring, hφ_eq 0]
  simpa only [zero_add] using hβ_per.intervalIntegral_add_eq (φ 0) 0

/-- Invariance of `algebraicArea` under `2π`-equivariant `C^1` reparametrizations. -/
theorem algebraicArea_comp_eq {γ : ℝ → ℝ²} (hγ : ContDiff ℝ 1 γ)
    (hper : Function.Periodic γ (2 * Real.pi)) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφ_eq : ∀ θ, φ (θ + 2 * Real.pi) = φ θ + 2 * Real.pi) :
    algebraicArea (γ ∘ φ) = algebraicArea γ := by
  obtain ⟨hdγ, hcγ'⟩ := contDiff_one_iff_deriv.mp hγ
  obtain ⟨hdφ, hcφ'⟩ := contDiff_one_iff_deriv.mp hφ
  rw [algebraicArea_def, algebraicArea_def]; congr 1
  let F : ℝ → ℝ := fun u ↦ ⟪rot90 (γ u), deriv γ u⟫_ℝ
  simp_rw [show ∀ θ, ⟪rot90 ((γ ∘ φ) θ), deriv (γ ∘ φ) θ⟫_ℝ = (F ∘ φ) θ * deriv φ θ from
    fun θ ↦ by rw [deriv.scomp θ (hdγ (φ θ)) (hdφ θ), real_inner_smul_right,
      Function.comp_apply, Function.comp_apply, mul_comm]]
  have hF_per : Function.Periodic F (2 * Real.pi) := fun u ↦ by
    simp only [F, hper u, hper.deriv u]
  rw [intervalIntegral.integral_comp_mul_deriv (g := F) (fun θ _ ↦ (hdφ θ).hasDerivAt)
      hcφ'.continuousOn ((rot90.continuous.comp hγ.continuous).inner hcγ'),
    show (2 * Real.pi : ℝ) = 0 + 2 * Real.pi by ring, hφ_eq 0]
  simpa only [zero_add] using hF_per.intervalIntegral_add_eq (φ 0) 0

/-- Support-function curvature integral representation of `algebraicLength`. -/
theorem algebraicLength_eq_integral_add_deriv_deriv {γ : ℝ → ℝ²}
    (hγ : IsClosedUnitLegendreCurve γ) : algebraicLength γ unitOuterNormal =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (legendreSupportFun γ θ + deriv (deriv (legendreSupportFun γ)) θ) := by
  rw [algebraicLength_def]
  exact intervalIntegral.integral_congr fun θ _ ↦
    legendreCurvatureBeta_eq_supportFun_add_deriv_deriv hγ θ

/-- Support-function representation `L = ∫_0^{2π} p(θ) dθ` of `algebraicLength`. -/
theorem algebraicLength_eq_integral_supportFun {γ : ℝ → ℝ²} (hγ : IsClosedUnitLegendreCurve γ) :
    algebraicLength γ unitOuterNormal = ∫ θ in (0 : ℝ)..(2 * Real.pi), legendreSupportFun γ θ := by
  have hp := contDiff_legendreSupportFun hγ; have hper := periodic_legendreSupportFun hγ
  obtain ⟨_, hp'⟩ := contDiff_infty_iff_deriv.mp hp
  obtain ⟨hdp', hp''⟩ := contDiff_infty_iff_deriv.mp hp'
  rw [algebraicLength_eq_integral_add_deriv_deriv hγ,
    integral_two_pi_add (legendreSupportFun γ) (deriv (deriv (legendreSupportFun γ)))
      hp.continuous hp''.continuous,
    integral_two_pi_eq_sub (deriv (legendreSupportFun γ)) (deriv (deriv (legendreSupportFun γ)))
      (fun θ ↦ (hdp' θ).hasDerivAt) hp''.continuous,
    show (2 * Real.pi : ℝ) = 0 + 2 * Real.pi by ring, hper.deriv 0, sub_self, add_zero]

/-- Support-function formula `A = (1 / 2) * ∫_0^{2π} p(θ) * (p(θ) + p''(θ)) dθ`. -/
theorem algebraicArea_eq_integral_supportFun {γ : ℝ → ℝ²} (hγ : IsClosedUnitLegendreCurve γ) :
    algebraicArea γ = (1 / 2) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      legendreSupportFun γ θ *
        (legendreSupportFun γ θ + deriv (deriv (legendreSupportFun γ)) θ) := by
  rw [algebraicArea_def]; congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [hγ.1.deriv_curve_univ θ, legendreMovingNormal_unitOuterNormal,
    legendreCurvatureBeta_eq_supportFun_add_deriv_deriv hγ θ]
  conv_lhs => rw [congr_fun (curveOfSupportFun_legendreSupportFun hγ).symm θ]
  rw [curveOfSupportFun_def, map_add, map_smul, map_smul, rot90_unitOuterNormal,
    rot90_unitTangent, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right, inner_neg_left, inner_unitTangent_unitTangent,
    inner_unitOuterNormal_unitTangent, sub_self, Real.cos_zero]
  ring

/-- Integration-by-parts formula `A = (1 / 2) * ∫_0^{2π} (p(θ)^2 - p'(θ)^2) dθ`. -/
theorem algebraicArea_eq_half_integral_sq_sub_deriv_sq {γ : ℝ → ℝ²}
    (hγ : IsClosedUnitLegendreCurve γ) :
    algebraicArea γ = (1 / 2) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (legendreSupportFun γ θ ^ 2 - deriv (legendreSupportFun γ) θ ^ 2) := by
  have hp := contDiff_legendreSupportFun hγ; have hper := periodic_legendreSupportFun hγ
  obtain ⟨hdp, hp'⟩ := contDiff_infty_iff_deriv.mp hp
  obtain ⟨hdp', hp''⟩ := contDiff_infty_iff_deriv.mp hp'
  rw [algebraicArea_eq_integral_supportFun hγ]; congr 1
  simp_rw [show ∀ θ, legendreSupportFun γ θ *
      (legendreSupportFun γ θ + deriv (deriv (legendreSupportFun γ)) θ) =
      (legendreSupportFun γ θ ^ 2 - deriv (legendreSupportFun γ) θ ^ 2) +
        (deriv (legendreSupportFun γ) θ ^ 2 +
          legendreSupportFun γ θ * deriv (deriv (legendreSupportFun γ)) θ) from fun _ ↦ by ring]
  rw [integral_two_pi_add
      (fun θ ↦ legendreSupportFun γ θ ^ 2 - deriv (legendreSupportFun γ) θ ^ 2)
      (fun θ ↦ deriv (legendreSupportFun γ) θ ^ 2 +
        legendreSupportFun γ θ * deriv (deriv (legendreSupportFun γ)) θ)
      ((hp.continuous.pow 2).sub (hp'.continuous.pow 2))
      ((hp'.continuous.pow 2).add (hp.continuous.mul hp''.continuous)),
    integral_two_pi_eq_sub
      (fun s ↦ legendreSupportFun γ s * deriv (legendreSupportFun γ) s)
      (fun θ ↦ deriv (legendreSupportFun γ) θ ^ 2 +
        legendreSupportFun γ θ * deriv (deriv (legendreSupportFun γ)) θ)
      (fun θ ↦ (((hdp θ).hasDerivAt.mul (hdp' θ).hasDerivAt).congr_deriv (by ring)))
      ((hp'.continuous.pow 2).add (hp.continuous.mul hp''.continuous)),
    show (2 * Real.pi : ℝ) = 0 + 2 * Real.pi by ring, hper 0, hper.deriv 0, sub_self, add_zero]

private lemma hasDerivAt_cos_two_mul (θ : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (2 * s)) (-2 * Real.sin (2 * θ)) θ :=
  ((Real.hasDerivAt_cos (2 * θ)).scomp θ ((hasDerivAt_id θ).const_mul (2 : ℝ)) :
    HasDerivAt (fun s ↦ Real.cos (2 * s)) _ θ).congr_deriv (by ring)

private lemma hasDerivAt_sin_two_mul (θ : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (2 * s)) (2 * Real.cos (2 * θ)) θ :=
  ((Real.hasDerivAt_sin (2 * θ)).scomp θ ((hasDerivAt_id θ).const_mul (2 : ℝ)) :
    HasDerivAt (fun s ↦ Real.sin (2 * s)) _ θ).congr_deriv (by ring)

private lemma sin_cos_four_pi :
    Real.sin (2 * (2 * Real.pi)) = 0 ∧ Real.cos (2 * (2 * Real.pi)) = 1 := by
  rw [show 2 * (2 * Real.pi) = 0 + 2 * Real.pi + 2 * Real.pi by ring, Real.sin_add_two_pi,
    Real.sin_add_two_pi, Real.sin_zero, Real.cos_add_two_pi, Real.cos_add_two_pi, Real.cos_zero]
  exact ⟨rfl, rfl⟩

private lemma integral_cos_sin_combination (a₁ b₁ : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), (a₁ * Real.cos θ + b₁ * Real.sin θ) * Real.cos θ =
        Real.pi * a₁) ∧
      (∫ θ in (0 : ℝ)..(2 * Real.pi), (a₁ * Real.cos θ + b₁ * Real.sin θ) * Real.sin θ =
        Real.pi * b₁) := by
  obtain ⟨hs4, hc4⟩ := sin_cos_four_pi
  refine ⟨?_, ?_⟩
  · rw [integral_two_pi_eq_sub
      (fun θ ↦ a₁ * (θ / 2 + Real.sin (2 * θ) / 4) - b₁ * (Real.cos (2 * θ) / 4))
      (fun θ ↦ (a₁ * Real.cos θ + b₁ * Real.sin θ) * Real.cos θ)
      (fun θ ↦ (((((hasDerivAt_id θ).div_const 2).add
        ((hasDerivAt_sin_two_mul θ).div_const 4)).const_mul a₁).sub
        (((hasDerivAt_cos_two_mul θ).div_const 4).const_mul b₁)).congr_deriv
        (by rw [Real.cos_two_mul, Real.sin_two_mul]; ring)) (by fun_prop)]
    simp only [mul_zero, Real.sin_zero, Real.cos_zero, hs4, hc4]; ring
  · rw [integral_two_pi_eq_sub
      (fun θ ↦ -a₁ * (Real.cos (2 * θ) / 4) + b₁ * (θ / 2 - Real.sin (2 * θ) / 4))
      (fun θ ↦ (a₁ * Real.cos θ + b₁ * Real.sin θ) * Real.sin θ)
      (fun θ ↦ ((((hasDerivAt_cos_two_mul θ).div_const 4).const_mul (-a₁)).add
        ((((hasDerivAt_id θ).div_const 2).sub
          ((hasDerivAt_sin_two_mul θ).div_const 4)).const_mul b₁)).congr_deriv
        (by have h1 := Real.cos_sq_add_sin_sq θ; rw [Real.cos_two_mul, Real.sin_two_mul]
            linear_combination -b₁ * h1)) (by fun_prop)]
    simp only [mul_zero, Real.sin_zero, Real.cos_zero, hs4, hc4]; ring

/-- **Steiner point** `S(γ) = (a₁, b₁)` of a planar curve `γ`. -/
noncomputable def steinerPoint (γ : ℝ → ℝ²) : ℝ² :=
  WithLp.toLp 2
    ![(1 / Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi), legendreSupportFun γ θ * Real.cos θ,
      (1 / Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi), legendreSupportFun γ θ * Real.sin θ]

/-- Definitional unfolding of `Geometry.steinerPoint`. -/
theorem steinerPoint_def (γ : ℝ → ℝ²) : steinerPoint γ = WithLp.toLp 2
    ![(1 / Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi), legendreSupportFun γ θ * Real.cos θ,
      (1 / Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi), legendreSupportFun γ θ * Real.sin θ] := by rfl

/-- First coordinate of `Geometry.steinerPoint`. -/
@[simp, grind =] theorem steinerPoint_apply_zero (γ : ℝ → ℝ²) : steinerPoint γ 0 =
    (1 / Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi), legendreSupportFun γ θ * Real.cos θ := by
  rw [steinerPoint_def]; simp

/-- Second coordinate of `Geometry.steinerPoint`. -/
@[simp, grind =] theorem steinerPoint_apply_one (γ : ℝ → ℝ²) : steinerPoint γ 1 =
    (1 / Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi), legendreSupportFun γ θ * Real.sin θ := by
  rw [steinerPoint_def]; simp

/-- **Centered support function** `p_γ(θ) - S(γ)_0 cos θ - S(γ)_1 sin θ` of a planar curve `γ`. -/
noncomputable def centeredSupportFun (γ : ℝ → ℝ²) (θ : ℝ) : ℝ :=
  legendreSupportFun γ θ - steinerPoint γ 0 * Real.cos θ - steinerPoint γ 1 * Real.sin θ

/-- Definitional unfolding of `Geometry.centeredSupportFun`. -/
theorem centeredSupportFun_def (γ : ℝ → ℝ²) (θ : ℝ) : centeredSupportFun γ θ =
    legendreSupportFun γ θ - steinerPoint γ 0 * Real.cos θ -
      steinerPoint γ 1 * Real.sin θ := by
  rfl

/-- `centeredSupportFun γ` equals the support function of `θ ↦ γ θ - steinerPoint γ`. -/
theorem centeredSupportFun_eq_legendreSupportFun_sub_steinerPoint (γ : ℝ → ℝ²) :
    centeredSupportFun γ = legendreSupportFun (fun θ ↦ γ θ - steinerPoint γ) := by
  funext θ; rw [centeredSupportFun_def, legendreSupportFun_def, legendreSupportFun_def,
    inner_sub_left, inner_eq_coord (steinerPoint γ) (unitOuterNormal θ)]
  simp only [unitOuterNormal_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

/-- Reconstructing from `centeredSupportFun γ` translates `γ` by `-steinerPoint γ`. -/
theorem curveOfSupportFun_centeredSupportFun {γ : ℝ → ℝ²} (hγ : IsClosedUnitLegendreCurve γ)
    (θ : ℝ) : curveOfSupportFun (centeredSupportFun γ) θ = γ θ - steinerPoint γ := by
  rw [centeredSupportFun_eq_legendreSupportFun_sub_steinerPoint]
  exact congr_fun (curveOfSupportFun_legendreSupportFun (hγ.sub_const (steinerPoint γ))) θ

/-- `centeredSupportFun γ` has vanishing first-harmonic (`cos` and `sin`) integrals. -/
theorem integral_centeredSupportFun_mul_cos_sin_eq_zero {γ : ℝ → ℝ²}
    (hγ : IsClosedUnitLegendreCurve γ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), centeredSupportFun γ θ * Real.cos θ = 0) ∧
      (∫ θ in (0 : ℝ)..(2 * Real.pi), centeredSupportFun γ θ * Real.sin θ = 0) := by
  have hp : Continuous (legendreSupportFun γ) := (contDiff_legendreSupportFun hγ).continuous
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  obtain ⟨hc_int, hs_int⟩ := integral_cos_sin_combination (steinerPoint γ 0) (steinerPoint γ 1)
  refine ⟨?_, ?_⟩
  · simp_rw [show ∀ θ, centeredSupportFun γ θ * Real.cos θ = legendreSupportFun γ θ * Real.cos θ -
        (steinerPoint γ 0 * Real.cos θ + steinerPoint γ 1 * Real.sin θ) * Real.cos θ from
      fun θ ↦ by rw [centeredSupportFun_def]; ring]
    rw [integral_two_pi_sub (fun θ ↦ legendreSupportFun γ θ * Real.cos θ)
      (fun θ ↦ (steinerPoint γ 0 * Real.cos θ + steinerPoint γ 1 * Real.sin θ) * Real.cos θ)
      (hp.mul Real.continuous_cos) (by fun_prop), hc_int, steinerPoint_apply_zero]
    field_simp [hpi]; ring
  · simp_rw [show ∀ θ, centeredSupportFun γ θ * Real.sin θ = legendreSupportFun γ θ * Real.sin θ -
        (steinerPoint γ 0 * Real.cos θ + steinerPoint γ 1 * Real.sin θ) * Real.sin θ from
      fun θ ↦ by rw [centeredSupportFun_def]; ring]
    rw [integral_two_pi_sub (fun θ ↦ legendreSupportFun γ θ * Real.sin θ)
      (fun θ ↦ (steinerPoint γ 0 * Real.cos θ + steinerPoint γ 1 * Real.sin θ) * Real.sin θ)
      (hp.mul Real.continuous_sin) (by fun_prop), hs_int, steinerPoint_apply_one]
    field_simp [hpi]; ring

/-- Centering by `steinerPoint γ` preserves `β`, `algebraicLength`, and `algebraicArea`. -/
theorem centeredSupportFun_invariants {γ : ℝ → ℝ²} (hγ : IsClosedUnitLegendreCurve γ) :
    legendreCurvatureBeta (curveOfSupportFun (centeredSupportFun γ)) unitOuterNormal =
        legendreCurvatureBeta γ unitOuterNormal ∧
      algebraicLength (curveOfSupportFun (centeredSupportFun γ)) unitOuterNormal =
        algebraicLength γ unitOuterNormal ∧
      algebraicArea (curveOfSupportFun (centeredSupportFun γ)) = algebraicArea γ := by
  rw [show curveOfSupportFun (centeredSupportFun γ) = fun θ ↦ γ θ - steinerPoint γ from
    funext (curveOfSupportFun_centeredSupportFun hγ)]
  exact ⟨funext fun θ ↦ legendreCurvatureBeta_sub_const γ unitOuterNormal (steinerPoint γ) θ,
    algebraicLength_sub_const γ unitOuterNormal (steinerPoint γ),
    algebraicArea_sub_const (hγ.contDiff.of_le (by decide)) hγ.periodic (steinerPoint γ)⟩

/-- Mean Fourier coefficient `a₀(p) = (1 / (2π)) * ∫_0^{2π} p(θ) dθ`. -/
noncomputable def supportMean (p : ℝ → ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), p θ

/-- Definitional unfolding of `Geometry.supportMean`. -/
theorem supportMean_def (p : ℝ → ℝ) :
    supportMean p = (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), p θ := by rfl

/-- Real cosine Fourier coefficient `a_k(p) = (1 / π) * ∫_0^{2π} p(θ) cos(k θ) dθ`. -/
noncomputable def supportCosCoeff (p : ℝ → ℝ) (k : ℕ) : ℝ :=
  (1 / Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi), p θ * Real.cos (k * θ)

/-- Definitional unfolding of `Geometry.supportCosCoeff`. -/
theorem supportCosCoeff_def (p : ℝ → ℝ) (k : ℕ) : supportCosCoeff p k =
    (1 / Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi), p θ * Real.cos (k * θ) := by rfl

/-- Real sine Fourier coefficient `b_k(p) = (1 / π) * ∫_0^{2π} p(θ) sin(k θ) dθ`. -/
noncomputable def supportSinCoeff (p : ℝ → ℝ) (k : ℕ) : ℝ :=
  (1 / Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi), p θ * Real.sin (k * θ)

/-- Definitional unfolding of `Geometry.supportSinCoeff`. -/
theorem supportSinCoeff_def (p : ℝ → ℝ) (k : ℕ) : supportSinCoeff p k =
    (1 / Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi), p θ * Real.sin (k * θ) := by rfl

/-- Fourier mean identity `L = 2π a₀(p)` for a closed unit-normal Legendre curve. -/
theorem algebraicLength_eq_two_pi_mul_supportMean {γ : ℝ → ℝ²}
    (hγ : IsClosedUnitLegendreCurve γ) :
    algebraicLength γ unitOuterNormal = 2 * Real.pi * supportMean (legendreSupportFun γ) := by
  rw [algebraicLength_eq_integral_supportFun hγ, supportMean_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp [hpi]

/-- Fourier mean identity `L(Γ_p, unitOuterNormal) = 2π a₀(p)` for a smooth `2π`-periodic `p`. -/
theorem algebraicLength_curveOfSupportFun_eq_two_pi_mul_supportMean {p : ℝ → ℝ}
    (hp : ContDiff ℝ ∞ p) (hper : Function.Periodic p (2 * Real.pi)) :
    algebraicLength (curveOfSupportFun p) unitOuterNormal = 2 * Real.pi * supportMean p := by
  simpa only [legendreSupportFun_curveOfSupportFun] using
    algebraicLength_eq_two_pi_mul_supportMean
      (isClosedUnitLegendreCurve_curveOfSupportFun hp hper)

private lemma fourierCoeffOn_two_pi_ofReal_zero {p : ℝ → ℝ} :
    AddCircle.fourierCoeffOn Real.two_pi_pos (fun θ ↦ (p θ : ℂ)) 0 = (supportMean p : ℂ) := by
  rw [AddCircle.fourierCoeffOn_eq_integral, supportMean_def]
  simp [sub_zero, Complex.real_smul, intervalIntegral.integral_ofReal]

private lemma norm_sq_fourierCoeffOn_two_pi_ofReal_nat {p : ℝ → ℝ} (hp : Continuous p) (k : ℕ) :
    ‖AddCircle.fourierCoeffOn Real.two_pi_pos (fun θ ↦ (p θ : ℂ)) (k : ℤ)‖ ^ 2 +
      ‖AddCircle.fourierCoeffOn Real.two_pi_pos (fun θ ↦ (p θ : ℂ)) (-(k : ℤ))‖ ^ 2 =
      (1 / 2) * (supportCosCoeff p k ^ 2 + supportSinCoeff p k ^ 2) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hker : ∀ (s : ℤ) (θ : ℝ), AddCircle.fourier (-s) (θ : AddCircle (2 * Real.pi -
    0)) • (p θ : ℂ) =
      ((p θ * Real.cos (s * θ) : ℝ) : ℂ) - ((p θ * Real.sin (s * θ) : ℝ) : ℂ) * Complex.I :=
    fun s θ ↦ by
      rw [smul_eq_mul, AddCircle.fourier_coe_apply]
      have hexp : 2 * (Real.pi : ℂ) * Complex.I * (-s : ℤ) * (θ : ℂ) /
          ((2 * Real.pi - 0 : ℝ) : ℂ) = ((-(s * θ) : ℝ) : ℂ) * Complex.I := by
        push_cast; field_simp [hpi]; ring
      rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]; push_cast; ring
  have heval (s : ℤ) : AddCircle.fourierCoeffOn Real.two_pi_pos (fun θ ↦ (p θ : ℂ)) s =
      (((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), p θ * Real.cos (s * θ) : ℝ) : ℂ) -
      (((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), p θ * Real.sin (s * θ) : ℝ) : ℂ) *
        Complex.I := by
    rw [AddCircle.fourierCoeffOn_eq_integral]; simp_rw [hker s]
    have hc1 : Continuous fun θ : ℝ ↦ ((p θ * Real.cos (s * θ) : ℝ) : ℂ) := by fun_prop
    have hc2 : Continuous fun θ : ℝ ↦ ((p θ * Real.sin (s * θ) : ℝ) : ℂ) * Complex.I := by
      fun_prop
    rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal, sub_zero, Complex.real_smul]; push_cast; ring
  have hnorm_sub (x y : ℝ) : ‖(x : ℂ) - (y : ℂ) * Complex.I‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, show (x : ℂ) - (y : ℂ) * Complex.I = ⟨x, -y⟩ by
      apply Complex.ext <;> simp, Complex.normSq_mk]; ring
  rw [heval (k : ℤ), heval (-(k : ℤ)), hnorm_sub, hnorm_sub]
  simp only [Int.cast_natCast, Int.cast_neg, neg_mul, Real.cos_neg, Real.sin_neg, mul_neg,
    intervalIntegral.integral_neg, supportCosCoeff_def, supportSinCoeff_def]; ring

private lemma memLp_two_Ioc_two_pi {f : ℝ → ℂ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Ioc 0 (2 * Real.pi))) :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
      ((hf.norm.pow 2).intervalIntegrable 0 (2 * Real.pi)))

/-- **Fourier–Parseval series representation of algebraic area.** -/
theorem hasSum_algebraicArea_curveOfSupportFun {p : ℝ → ℝ}
    (hp : ContDiff ℝ ∞ p) (hper : Function.Periodic p (2 * Real.pi)) :
    HasSum (fun k : ℕ ↦ (Real.pi / 2) * (1 - ((k + 2 : ℕ) : ℝ) ^ 2) *
        (supportCosCoeff p (k + 2) ^ 2 + supportSinCoeff p (k + 2) ^ 2))
      (algebraicArea (curveOfSupportFun p) - Real.pi * supportMean p ^ 2) := by
  obtain ⟨hdp, hp'⟩ := contDiff_infty_iff_deriv.mp hp
  let f : ℝ → ℂ := fun θ ↦ (p θ : ℂ)
  let f' : ℝ → ℂ := fun θ ↦ ((deriv p θ : ℝ) : ℂ)
  have hf_ac : AbsolutelyContinuousOnInterval f 0 (2 * Real.pi) :=
    ((Complex.ofRealCLM.contDiff.comp hp).of_le (by decide)).contDiffOn
      |>.absolutelyContinuousOnInterval
  have hff' : ∀ᵐ θ, θ ∈ Set.uIoc 0 (2 * Real.pi) → HasDerivAt f (f' θ) θ :=
    Filter.Eventually.of_forall fun θ _ ↦
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (hdp θ).hasDerivAt
  have hfab : f 0 = f (2 * Real.pi) := by
    dsimp only [f]; rw [show (2 * Real.pi : ℝ) = 0 + 2 * Real.pi by ring, hper 0]
  have hfL2 := memLp_two_Ioc_two_pi (f := f) (Complex.continuous_ofReal.comp hp.continuous)
  have hf'L2 := memLp_two_Ioc_two_pi (f := f') (Complex.continuous_ofReal.comp hp'.continuous)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hP0 : HasSum (fun n : ℤ ↦ Real.pi * ‖AddCircle.fourierCoeffOn Real.two_pi_pos f n‖ ^ 2)
      ((1 / 2) * ∫ θ in (0 : ℝ)..(2 * Real.pi), p θ ^ 2) := by
    convert (AddCircle.hasSum_sq_fourierCoeffOn Real.two_pi_pos hfL2).mul_left Real.pi using 1
    simp only [smul_eq_mul, f, Complex.norm_real, Real.norm_eq_abs, sq_abs, sub_zero]
    field_simp [hpi]
  have hP1 : HasSum (fun n : ℤ ↦
    Real.pi * (n : ℝ) ^ 2 * ‖AddCircle.fourierCoeffOn Real.two_pi_pos f n‖ ^ 2)
      ((1 / 2) * ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv p θ ^ 2) := by
    convert (TauCeti.hasSum_sq_frequency_mul_sq_fourierCoeffOn Real.two_pi_pos hf_ac hff' hfab
      hf'L2).mul_left Real.pi using 1
    · funext n; rw [sub_zero]; field_simp [hpi]
    · simp only [f', Complex.norm_real, Real.norm_eq_abs, sq_abs, sub_zero]; field_simp [hpi]
  let g : ℤ → ℝ :=
    fun n ↦ Real.pi * (1 - (n : ℝ) ^ 2) * ‖AddCircle.fourierCoeffOn Real.two_pi_pos f n‖ ^ 2
  have hZ : HasSum g (algebraicArea (curveOfSupportFun p)) := by
    have harea := algebraicArea_eq_half_integral_sq_sub_deriv_sq
      (isClosedUnitLegendreCurve_curveOfSupportFun hp hper)
    rw [legendreSupportFun_curveOfSupportFun] at harea
    convert hP0.sub hP1 using 1
    · funext n; simp only [g]; ring
    · rw [harea, integral_two_pi_sub (fun θ ↦ p θ ^ 2) (fun θ ↦ deriv p θ ^ 2)
        (hp.continuous.pow 2) (hp'.continuous.pow 2)]; ring
  obtain ⟨hpos, hneg⟩ := summable_int_iff_summable_nat_and_neg.mp hZ.summable
  have hS : (∑' k : ℕ, g k) + (∑' k : ℕ, g (-k)) - g 0 = algebraicArea (curveOfSupportFun p) :=
    (hpos.hasSum.of_nat_of_neg hneg.hasSum).unique hZ
  have hs1 : HasSum (fun k : ℕ ↦ g ((k + 2 : ℕ) : ℤ)) ((∑' k : ℕ, g k) - (g 0 + g 1)) := by
    rw [hasSum_nat_add_iff (f := fun k : ℕ ↦ g (k : ℤ)) 2, Finset.sum_range_succ,
      Finset.sum_range_one, Nat.cast_zero, Nat.cast_one, sub_add_cancel]; exact hpos.hasSum
  have hs2 : HasSum (fun k : ℕ ↦ g (-((k + 2 : ℕ) : ℤ)))
      ((∑' k : ℕ, g (-k)) - (g 0 + g (-1))) := by
    rw [hasSum_nat_add_iff (f := fun k : ℕ ↦ g (-k)) 2, Finset.sum_range_succ,
      Finset.sum_range_one, Nat.cast_zero, neg_zero, Nat.cast_one, sub_add_cancel]
    exact hneg.hasSum
  have hg0 : g 0 = Real.pi * supportMean p ^ 2 := by
    simp only [g, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero, mul_one, f, fourierCoeffOn_two_pi_ofReal_zero, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  convert hs1.add hs2 using 1
  · funext k
    simp only [g, Nat.cast_add, Nat.cast_ofNat, Int.cast_add, Int.cast_natCast, Int.cast_ofNat,
      Int.cast_neg, even_two.neg_pow]
    have hpair := norm_sq_fourierCoeffOn_two_pi_ofReal_nat hp.continuous (k + 2)
    simp only [f] at hpair ⊢; push_cast at hpair ⊢
    linear_combination -Real.pi * (1 - ((k : ℝ) + 2) ^ 2) * hpair
  · have hg1 : g 1 = 0 ∧ g (-1) = 0 := ⟨by simp [g], by simp [g]⟩
    linarith [hS, hg0, hg1.1, hg1.2]

/-- Fourier–Parseval series representation of `algebraicArea γ` for closed unit-normal Legendre
curves. -/
theorem hasSum_algebraicArea {γ : ℝ → ℝ²} (hγ : IsClosedUnitLegendreCurve γ) :
    HasSum (fun k : ℕ ↦ (Real.pi / 2) * (1 - ((k + 2 : ℕ) : ℝ) ^ 2) *
        (supportCosCoeff (legendreSupportFun γ) (k + 2) ^ 2 +
          supportSinCoeff (legendreSupportFun γ) (k + 2) ^ 2))
      (algebraicArea γ - Real.pi * supportMean (legendreSupportFun γ) ^ 2) := by
  have h := hasSum_algebraicArea_curveOfSupportFun
    (contDiff_legendreSupportFun hγ) (periodic_legendreSupportFun hγ)
  rwa [curveOfSupportFun_legendreSupportFun hγ] at h

end LengthAreaFourier

end Geometry
