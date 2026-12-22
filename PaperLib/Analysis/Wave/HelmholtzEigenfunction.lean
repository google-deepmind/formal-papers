/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.InnerProductSpace.Laplacian.DriftMaximumPrinciple
import TauCeti.Analysis.InnerProductSpace.Laplacian.ParametricIntegral
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate
import TauCeti.Probability.Distributions.Uniform.Sphere.OneDimensional

/-!
# Positive Radial Entire Helmholtz Eigenfunctions on Euclidean Space

For `N : ℕ`, the canonical **spherical Helmholtz eigenfunction** on `ℝ^N` is the normalized
unit-sphere average `sphericalHelmholtz N x := ⨍ ω : sphere 0 1, exp ⟪x, ω⟫_ℝ ∂volume.toSphere`,
with rescaling `sphericalHelmholtzScaled N lam x := sphericalHelmholtz N (lam • x)`. For `N ≥ 1`,
it is positive (`≥ 1`), bounded above by `exp ‖x‖`, orthogonally invariant, real analytic
(`ContDiff ℝ ⊤`), and solves `Δ φ = φ` (`Δ φ_λ = λ² φ_λ`). It equals `cosh (x 0)` when `N = 1`,
admits a codimension-1 polar-slice integral for `N ≥ 2`, satisfies two-sided global
Yordanov–Zhang bounds `(1 + ‖x‖)^(-(N-1)/2) exp ‖x‖`, and yields scaled ball `L^θ` bounds.

## Main declarations

* `TauCeti.sphericalHelmholtz`, `TauCeti.sphericalHelmholtzScaled`, and `@[simp]`/`_def` API
* `TauCeti.sphericalHelmholtz_pos`, `TauCeti.one_le_sphericalHelmholtz`,
  `TauCeti.sphericalHelmholtz_le_exp_norm`, `TauCeti.sphericalHelmholtz_comp_linearIsometryEquiv`,
  `TauCeti.abs_sphericalHelmholtzScaled_sub_one_le_on_closedBall`,
  `TauCeti.tendsto_sSup_sphericalHelmholtzScaled_closedBall_nhdsWithin_zero`
* `TauCeti.sphericalHelmholtz_dim_one`, `TauCeti.sphericalHelmholtz_dim_one_eq_add_exp_div_two`
* `TauCeti.analyticOnNhd_sphericalHelmholtz`, `TauCeti.contDiff_sphericalHelmholtz`,
  `TauCeti.contDiff_sphericalHelmholtzScaled`, `TauCeti.laplacian_sphericalHelmholtz`,
  `TauCeti.laplacian_sphericalHelmholtzScaled`
* `TauCeti.sphericalHelmholtz_eq_polarSlice_integral`,
  `TauCeti.sphericalHelmholtzScaled_eq_polarSlice_integral`
* `TauCeti.exists_sphericalHelmholtz_bounds`, `TauCeti.exists_sphericalHelmholtzScaled_bounds`
* `TauCeti.integrableOn_sphericalHelmholtzScaled_rpow`,
  `TauCeti.exists_integral_closedBall_sphericalHelmholtzScaled_rpow_le_scaleInvariant`,
  `TauCeti.exists_integral_ball_sphericalHelmholtzScaled_rpow_le_scaleInvariant`,
  `TauCeti.exists_integral_closedBall_sphericalHelmholtzScaled_rpow_le`,
  `TauCeti.exists_integral_ball_sphericalHelmholtzScaled_rpow_le`,
  `TauCeti.exists_radius_integral_ball_sphericalHelmholtzScaled_rpow_le`
* Witnesses: `TauCeti.sphericalHelmholtz_dim_one_witness`,
  `TauCeti.sphericalHelmholtz_dim_three_zero_witness`,
  `TauCeti.not_sphericalHelmholtz_eq_unnormalized_polarSlice`,
  `TauCeti.not_laplacian_sphericalHelmholtzScaled_eq_sq_mul_sphericalHelmholtz`

## References

* Yi Zhou, Wei Han, *Blow up for some semilinear wave equations in multi-space dimensions*,
  arXiv:1207.5306 (2012) (source licensed under CC BY 3.0).
-/

public section

noncomputable section

open Complex Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set
open scoped ENNReal RealInnerProductSpace Topology

namespace TauCeti

/-! ### Definition and basic algebraic / symmetry API -/

section Basic

/-- The **spherical Helmholtz eigenfunction** on `ℝ^N`: normalized unit-sphere average of
`ω ↦ exp ⟪x, ω⟫_ℝ` against `volume.toSphere` (`0` when `N = 0`). -/
def sphericalHelmholtz (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ⨍ ω : sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
    Real.exp ⟪x, (ω : EuclideanSpace ℝ (Fin N))⟫_ℝ
      ∂(volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere

/-- The **rescaled spherical Helmholtz eigenfunction** `φ_λ(x) := φ(λ x)` on `ℝ^N`. -/
def sphericalHelmholtzScaled (N : ℕ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  sphericalHelmholtz N (lam • x)

/-- Definitional unfolding of `sphericalHelmholtz`. -/
theorem sphericalHelmholtz_def (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    sphericalHelmholtz N x =
      ⨍ ω : sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        Real.exp ⟪x, (ω : EuclideanSpace ℝ (Fin N))⟫_ℝ
          ∂(volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere := by rfl

/-- Definitional unfolding of `sphericalHelmholtzScaled`. -/
theorem sphericalHelmholtzScaled_def (N : ℕ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    sphericalHelmholtzScaled N lam x = sphericalHelmholtz N (lam • x) := by rfl

/-- Expresses `sphericalHelmholtz` as the normalized surface integral over the unit sphere. -/
theorem sphericalHelmholtz_eq_integral (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    sphericalHelmholtz N x =
      ((volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere.real univ)⁻¹ *
        ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
          Real.exp ⟪x, (ω : EuclideanSpace ℝ (Fin N))⟫_ℝ
            ∂(volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere := by
  rw [sphericalHelmholtz_def, average_eq, smul_eq_mul]

/-- Expresses `sphericalHelmholtz` as expectation against `Probability.uniformSphereMeasure`. -/
theorem sphericalHelmholtz_eq_integral_uniformSphereMeasure (N : ℕ)
    (x : EuclideanSpace ℝ (Fin N)) :
    sphericalHelmholtz N x =
      ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        Real.exp ⟪x, (ω : EuclideanSpace ℝ (Fin N))⟫_ℝ
          ∂Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N)) := by
  rw [Probability.uniformSphereMeasure_def, integral_smul_measure, ENNReal.toReal_inv,
    ← measureReal_def, sphericalHelmholtz_eq_integral, smul_eq_mul]

/-- In dimension `N = 0`, the unit sphere is empty and `sphericalHelmholtz 0` vanishes. -/
@[simp] theorem sphericalHelmholtz_dim_zero (x : EuclideanSpace ℝ (Fin 0)) :
    sphericalHelmholtz 0 x = 0 := by
  have : IsEmpty (sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) :=
    ⟨fun ω ↦ by simpa [Subsingleton.elim (ω : EuclideanSpace ℝ (Fin 0)) 0] using
      norm_eq_of_mem_sphere ω⟩
  simp [sphericalHelmholtz_eq_integral]

/-- At the origin in positive dimension, `sphericalHelmholtz N 0 = 1`. -/
@[simp] theorem sphericalHelmholtz_zero {N : ℕ} (hN : 0 < N) : sphericalHelmholtz N 0 = 1 := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have : NeZero (volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere :=
    ⟨(volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere_ne_zero⟩
  simp [sphericalHelmholtz_def]

/-- Scaling by `1` recovers `sphericalHelmholtz`. -/
@[simp] theorem sphericalHelmholtzScaled_one (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    sphericalHelmholtzScaled N 1 x = sphericalHelmholtz N x := by
  rw [sphericalHelmholtzScaled_def, one_smul]

/-- Value of `sphericalHelmholtzScaled` at the origin in positive dimension. -/
@[simp] theorem sphericalHelmholtzScaled_zero_arg {N : ℕ} (hN : 0 < N) (lam : ℝ) :
    sphericalHelmholtzScaled N lam 0 = 1 := by
  rw [sphericalHelmholtzScaled_def, smul_zero, sphericalHelmholtz_zero hN]

/-- Value of `sphericalHelmholtzScaled` at scale `0` in positive dimension. -/
@[simp] theorem sphericalHelmholtzScaled_zero_lam {N : ℕ} (hN : 0 < N)
    (x : EuclideanSpace ℝ (Fin N)) : sphericalHelmholtzScaled N 0 x = 1 := by
  rw [sphericalHelmholtzScaled_def, zero_smul, sphericalHelmholtz_zero hN]

/-- Positivity of `sphericalHelmholtz` in positive dimension `N ≥ 1`. -/
theorem sphericalHelmholtz_pos {N : ℕ} (hN : 0 < N) (x : EuclideanSpace ℝ (Fin N)) :
    0 < sphericalHelmholtz N x := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  rw [sphericalHelmholtz_eq_integral_uniformSphereMeasure]
  exact Probability.integral_exp_inner_uniformSphereMeasure_pos x

/-- Nonnegativity of `sphericalHelmholtz` in every dimension `N : ℕ`. -/
theorem sphericalHelmholtz_nonneg (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    0 ≤ sphericalHelmholtz N x := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [sphericalHelmholtz_dim_zero]
  · exact (sphericalHelmholtz_pos hN x).le

/-- **Orthogonal invariance** of `sphericalHelmholtz`: `φ(T x) = φ(x)` for every linear isometry
`T : ℝ^N ≃ₗᵢ[ℝ] ℝ^N`. -/
theorem sphericalHelmholtz_comp_linearIsometryEquiv {N : ℕ}
    (T : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) : sphericalHelmholtz N (T x) = sphericalHelmholtz N x := by
  rw [sphericalHelmholtz_eq_integral_uniformSphereMeasure,
    sphericalHelmholtz_eq_integral_uniformSphereMeasure]
  nth_rw 1 [← T.map_uniformSphereMeasure]
  rw [integral_map (by fun_prop) (by fun_prop)]
  exact integral_congr_ae (ae_of_all _ fun ω ↦
    congrArg Real.exp (T.inner_map_map x (ω : EuclideanSpace ℝ (Fin N))))

/-- Evenness `φ(-x) = φ(x)` of the spherical Helmholtz eigenfunction. -/
theorem sphericalHelmholtz_neg (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    sphericalHelmholtz N (-x) = sphericalHelmholtz N x := by
  simpa using sphericalHelmholtz_comp_linearIsometryEquiv
    (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin N))) x

/-- Sharp global lower bound `1 ≤ sphericalHelmholtz N x` for `N ≥ 1`. -/
theorem one_le_sphericalHelmholtz {N : ℕ} (hN : 0 < N) (x : EuclideanSpace ℝ (Fin N)) :
    1 ≤ sphericalHelmholtz N x := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let μ := Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N))
  let f (y : EuclideanSpace ℝ (Fin N)) (ω : sphere (0 : EuclideanSpace ℝ (Fin N)) 1) : ℝ :=
    Real.exp ⟪y, (ω : EuclideanSpace ℝ (Fin N))⟫_ℝ
  have hpos : Integrable (f x) μ := Probability.integrable_exp_inner_uniformSphereMeasure x
  have hneg : Integrable (f (-x)) μ := Probability.integrable_exp_inner_uniformSphereMeasure (-x)
  have heq : ∫ ω, f (-x) ω ∂μ = ∫ ω, f x ω ∂μ := by
    simpa [f, sphericalHelmholtz_eq_integral_uniformSphereMeasure] using sphericalHelmholtz_neg N x
  have hsymm : sphericalHelmholtz N x =
      ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        Real.cosh ⟪x, (ω : EuclideanSpace ℝ (Fin N))⟫_ℝ ∂μ := by
    rw [sphericalHelmholtz_eq_integral_uniformSphereMeasure]
    change ∫ ω, f x ω ∂μ = _
    rw [show ∫ ω, f x ω ∂μ = (∫ ω, f x ω ∂μ + ∫ ω, f (-x) ω ∂μ) / 2 by rw [heq]; ring,
      ← integral_add hpos hneg, ← integral_div]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by simp [f, Real.cosh_eq, inner_neg_left])
  have hcosh : Integrable (fun ω : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
      Real.cosh ⟪x, (ω : EuclideanSpace ℝ (Fin N))⟫_ℝ) μ := by
    simpa [f, Real.cosh_eq, inner_neg_left, div_eq_mul_inv] using
      (hpos.add hneg).mul_const (2 : ℝ)⁻¹
  rw [hsymm]
  calc (1 : ℝ) = ∫ _ : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, (1 : ℝ) ∂μ := by simp [μ]
    _ ≤ ∫ ω, Real.cosh ⟪x, (ω : EuclideanSpace ℝ (Fin N))⟫_ℝ ∂μ :=
        integral_mono (integrable_const _) hcosh fun ω ↦ by
          rw [Real.cosh_eq]
          linarith [Real.add_one_le_exp ⟪x, (ω : EuclideanSpace ℝ (Fin N))⟫_ℝ,
            Real.add_one_le_exp (-⟪x, (ω : EuclideanSpace ℝ (Fin N))⟫_ℝ)]

/-- Global exponential upper bound `sphericalHelmholtz N x ≤ exp ‖x‖` in every dimension. -/
theorem sphericalHelmholtz_le_exp_norm (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    sphericalHelmholtz N x ≤ Real.exp ‖x‖ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [sphericalHelmholtz_dim_zero]; exact (Real.exp_pos _).le
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let μ := Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N))
  rw [sphericalHelmholtz_eq_integral_uniformSphereMeasure]
  calc ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        Real.exp ⟪x, (ω : EuclideanSpace ℝ (Fin N))⟫_ℝ ∂μ
      ≤ ∫ _ : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, Real.exp ‖x‖ ∂μ :=
        integral_mono (Probability.integrable_exp_inner_uniformSphereMeasure x)
          (integrable_const _) fun ω ↦ Real.exp_le_exp.mpr
            (by simpa using real_inner_le_norm x (ω : EuclideanSpace ℝ (Fin N)))
    _ = Real.exp ‖x‖ := by simp [μ]

/-- Positivity of `sphericalHelmholtzScaled` for `N ≥ 1`. -/
theorem sphericalHelmholtzScaled_pos {N : ℕ} (hN : 0 < N) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : 0 < sphericalHelmholtzScaled N lam x :=
  sphericalHelmholtz_pos hN (lam • x)

/-- Nonnegativity of `sphericalHelmholtzScaled` in every dimension. -/
theorem sphericalHelmholtzScaled_nonneg (N : ℕ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    0 ≤ sphericalHelmholtzScaled N lam x := sphericalHelmholtz_nonneg N (lam • x)

/-- Lower bound `1 ≤ sphericalHelmholtzScaled N lam x` for `N ≥ 1`. -/
theorem one_le_sphericalHelmholtzScaled {N : ℕ} (hN : 0 < N) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : 1 ≤ sphericalHelmholtzScaled N lam x :=
  one_le_sphericalHelmholtz hN (lam • x)

/-- Upper bound `sphericalHelmholtzScaled N lam x ≤ exp (|lam| * ‖x‖)`. -/
theorem sphericalHelmholtzScaled_le_exp_abs (N : ℕ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    sphericalHelmholtzScaled N lam x ≤ Real.exp (|lam| * ‖x‖) := by
  simpa [sphericalHelmholtzScaled_def, norm_smul, Real.norm_eq_abs] using
    sphericalHelmholtz_le_exp_norm N (lam • x)

/-- Upper bound `sphericalHelmholtzScaled N lam x ≤ exp (lam * ‖x‖)` for `0 ≤ lam`. -/
theorem sphericalHelmholtzScaled_le_exp {N : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (x : EuclideanSpace ℝ (Fin N)) :
    sphericalHelmholtzScaled N lam x ≤ Real.exp (lam * ‖x‖) := by
  simpa [abs_of_nonneg hlam] using sphericalHelmholtzScaled_le_exp_abs N lam x

/-- Evenness of `sphericalHelmholtzScaled` in the scale parameter `lam`. -/
theorem sphericalHelmholtzScaled_neg (N : ℕ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    sphericalHelmholtzScaled N (-lam) x = sphericalHelmholtzScaled N lam x := by
  rw [sphericalHelmholtzScaled_def, neg_smul, sphericalHelmholtz_neg,
    ← sphericalHelmholtzScaled_def]

/-- Quantitative deviation bound `|φ_λ(x) - 1| ≤ exp (|λ| r₀) - 1` on `closedBall 0 r₀`. -/
theorem abs_sphericalHelmholtzScaled_sub_one_le_on_closedBall {N : ℕ} (hN : 0 < N) {r₀ : ℝ}
    (lam : ℝ) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ closedBall 0 r₀) :
    |sphericalHelmholtzScaled N lam x - 1| ≤ Real.exp (|lam| * r₀) - 1 := by
  have hlo := one_le_sphericalHelmholtzScaled hN lam x
  have hhi := sphericalHelmholtzScaled_le_exp_abs N lam x
  have hexp : Real.exp (|lam| * ‖x‖) ≤ Real.exp (|lam| * r₀) := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) (abs_nonneg lam))
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]; linarith

end Basic

/-! ### Exact one-dimensional formula -/

section DimensionOne

/-- In dimension `N = 1`, `sphericalHelmholtz 1 x = Real.cosh (x 0)`. -/
theorem sphericalHelmholtz_dim_one (x : EuclideanSpace ℝ (Fin 1)) :
    sphericalHelmholtz 1 x = Real.cosh (x 0) := by
  rw [sphericalHelmholtz_eq_integral_uniformSphereMeasure]
  let e : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  simpa [e, EuclideanSpace.inner_single_right] using
    Probability.integral_exp_inner_uniformSphereMeasure_of_finrank_eq_one
      (E := EuclideanSpace ℝ (Fin 1)) (by simp) x e

/-- Expanded exponential form `sphericalHelmholtz 1 x = (exp (x 0) + exp (-x 0)) / 2`. -/
theorem sphericalHelmholtz_dim_one_eq_add_exp_div_two (x : EuclideanSpace ℝ (Fin 1)) :
    sphericalHelmholtz 1 x = (Real.exp (x 0) + Real.exp (-x 0)) / 2 := by
  rw [sphericalHelmholtz_dim_one, Real.cosh_eq]

end DimensionOne

/-! ### Real analyticity, `ContDiff ℝ ⊤`, small-scale limits, and Helmholtz PDE -/

section AnalyticAndPDE

private def complexify (N : ℕ) : EuclideanSpace ℝ (Fin N) →L[ℝ] (Fin N → ℂ) :=
  (ContinuousLinearMap.piMap fun _ ↦ ofRealCLM).comp
    (EuclideanSpace.equiv (Fin N) ℝ).toContinuousLinearMap

private theorem complexify_apply {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    complexify N x i = x i := by simp [complexify]

/-- **Real analyticity** of `sphericalHelmholtz N` on all of `ℝ^N`. -/
theorem analyticOnNhd_sphericalHelmholtz (N : ℕ) :
    AnalyticOnNhd ℝ (sphericalHelmholtz N) univ := by
  intro x _
  set F : (Fin N → ℂ) → ℂ := fun z ↦
    ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      (1 : ℂ) • Complex.exp (∑ i, z i * complexify N (ω : EuclideanSpace ℝ (Fin N)) i)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere
  have hF : AnalyticAt ℂ F (complexify N x) := by
    refine analyticAt_integral_smul
      (f := fun p : (Fin N → ℂ) × (Fin N → ℂ) ↦ Complex.exp (∑ i, p.1 i * p.2 i))
      ((isCompact_sphere (0 : EuclideanSpace ℝ (Fin N)) 1).image (complexify N).continuous)
      ((complexify N).continuous.comp continuous_subtypeVal)
        (fun ω ↦ mem_image_of_mem _ ω.property) ?_
      (integrable_const (μ := (volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere) (1 : ℂ))
    rintro y _
    exact (Finset.analyticAt_fun_sum _ fun i _ ↦
      (analyticAt_pi_iff.1 analyticAt_fst i).mul
        (analyticAt_pi_iff.1 analyticAt_snd i)).cexp'
  have hreal : sphericalHelmholtz N = fun x' ↦
      ((volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere.real univ)⁻¹ *
        (F (complexify N x')).re := by
    ext x'; rw [sphericalHelmholtz_eq_integral]; congr 1
    have hpt : ∀ ω : sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        (1 : ℂ) • Complex.exp
          (∑ i, complexify N x' i * complexify N (ω : EuclideanSpace ℝ (Fin N)) i) =
            ((Real.exp ⟪x', (ω : EuclideanSpace ℝ (Fin N))⟫_ℝ : ℝ) : ℂ) := fun ω ↦ by
      rw [one_smul, ofReal_exp]; congr 1
      simp_rw [complexify_apply, ← ofReal_mul, ← ofReal_sum, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial, mul_comm ((ω : EuclideanSpace ℝ (Fin N)) _)]
    simp_rw [F, hpt]; rw [integral_complex_ofReal, ofReal_re]
  rw [hreal]
  exact analyticAt_const.mul
    ((reCLM.analyticAt _).comp (hF.restrictScalars.comp ((complexify N).analyticAt x)))

/-- `sphericalHelmholtz N` is smooth of every order `n : WithTop ℕ∞`, including `⊤`. -/
theorem contDiff_sphericalHelmholtz (N : ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (sphericalHelmholtz N) := (analyticOnNhd_sphericalHelmholtz N).contDiff

/-- `sphericalHelmholtzScaled N lam` is smooth of every order `n : WithTop ℕ∞`. -/
theorem contDiff_sphericalHelmholtzScaled (N : ℕ) (lam : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (sphericalHelmholtzScaled N lam) :=
  (contDiff_sphericalHelmholtz N).comp (contDiff_const_smul lam)

/-- Pointwise small-scale limit `lim_{λ → 0} φ_λ(x) = 1` for `N ≥ 1`. -/
theorem tendsto_sphericalHelmholtzScaled_nhds_zero {N : ℕ} (hN : 0 < N)
    (x : EuclideanSpace ℝ (Fin N)) :
    Tendsto (fun lam : ℝ ↦ sphericalHelmholtzScaled N lam x) (𝓝 0) (𝓝 1) := by
  have hc : Continuous (fun lam : ℝ ↦ sphericalHelmholtz N (lam • x)) :=
    (contDiff_sphericalHelmholtz N (n := 0)).continuous.comp (continuous_id.smul continuous_const)
  simpa [sphericalHelmholtzScaled_def, sphericalHelmholtz_zero hN] using
    (hc.continuousAt (x := 0)).tendsto

/-- Right-hand pointwise small-scale limit `lim_{λ → 0⁺} φ_λ(x) = 1` for `N ≥ 1`. -/
theorem tendsto_sphericalHelmholtzScaled_nhdsWithin_zero {N : ℕ} (hN : 0 < N)
    (x : EuclideanSpace ℝ (Fin N)) :
    Tendsto (fun lam : ℝ ↦ sphericalHelmholtzScaled N lam x) (𝓝[>] 0) (𝓝 1) :=
  (tendsto_sphericalHelmholtzScaled_nhds_zero hN x).mono_left nhdsWithin_le_nhds

/-- Uniform supremum limit `lim_{λ → 0⁺} sup_{x ∈ closedBall 0 r₀} φ_λ(x) = 1` for `N ≥ 1` and
`r₀ ≥ 0`. -/
theorem tendsto_sSup_sphericalHelmholtzScaled_closedBall_nhdsWithin_zero {N : ℕ} (hN : 0 < N)
    {r₀ : ℝ} (hr₀ : 0 ≤ r₀) :
    Tendsto (fun lam : ℝ ↦
      sSup (sphericalHelmholtzScaled N lam '' closedBall (0 : EuclideanSpace ℝ (Fin N)) r₀))
      (𝓝[>] 0) (𝓝 1) := by
  have h0 : (0 : EuclideanSpace ℝ (Fin N)) ∈ closedBall 0 r₀ := mem_closedBall_self hr₀
  have hbd : ∀ lam : ℝ, ∀ y ∈ sphericalHelmholtzScaled N lam ''
      closedBall (0 : EuclideanSpace ℝ (Fin N)) r₀, y ≤ Real.exp (|lam| * r₀) := by
    rintro lam _ ⟨x, hx, rfl⟩
    linarith [abs_sphericalHelmholtzScaled_sub_one_le_on_closedBall hN lam hx,
      le_abs_self (sphericalHelmholtzScaled N lam x - 1)]
  have htend : Tendsto (fun lam : ℝ ↦ Real.exp (|lam| * r₀)) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((by fun_prop : Continuous fun lam : ℝ ↦ Real.exp (|lam| * r₀)).continuousAt
      (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
    (fun lam ↦ (sphericalHelmholtzScaled_zero_arg hN lam).symm.trans_le
      (le_csSup ⟨Real.exp (|lam| * r₀), hbd lam⟩ ⟨0, h0, rfl⟩))
    (fun lam ↦ csSup_le ⟨_, ⟨0, h0, rfl⟩⟩ (hbd lam))

/-- **Modified Helmholtz eigenfunction equation**:
`Δ (sphericalHelmholtz N) x = sphericalHelmholtz N x` for all `N : ℕ` and `x : ℝ^N`. -/
theorem laplacian_sphericalHelmholtz (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    Δ (sphericalHelmholtz N) x = sphericalHelmholtz N x := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [show (sphericalHelmholtz 0 : EuclideanSpace ℝ (Fin 0) → ℝ) = fun _ ↦ 0 from
      funext sphericalHelmholtz_dim_zero]
  let c : ℝ := ((volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere.real univ)⁻¹
  let ψ : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦
    ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      (1 : ℝ) • Real.exp (1 * ⟪(ω : EuclideanSpace ℝ (Fin N)), y⟫_ℝ)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere
  have hphi_eq : sphericalHelmholtz N = c • ψ := by
    ext y; rw [sphericalHelmholtz_eq_integral]
    simp only [c, ψ, Pi.smul_apply, smul_eq_mul, one_mul, real_inner_comm]
  have hF : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
      Real.exp (1 * ⟪p.2, p.1⟫_ℝ)) univ :=
    (Real.contDiff_exp.comp (contDiff_const.mul
      (contDiff_inner.comp (contDiff_snd.prodMk contDiff_fst)))).contDiffOn
  have hψ_c : ContDiff ℝ 2 ψ := contDiff_iff_contDiffAt.2 fun _ ↦
    (contDiffOn_integral_smul_of_contDiffOn (n := 2) (integrable_const (1 : ℝ))
      continuous_subtypeVal isOpen_univ hF (fun _ _ _ ↦ trivial)).contDiffAt univ_mem
  have hΔψ : Δ ψ x = ψ x := by
    rw [laplacian_integral_smul_of_contDiffOn (integrable_const (1 : ℝ)) continuous_subtypeVal
      isOpen_univ hF (fun _ ↦ trivial)]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only; rw [laplacian_exp_inner, norm_eq_of_mem_sphere ω]; ring
  rw [hphi_eq, laplacian_smul c hψ_c.contDiffAt, hΔψ]; rfl

/-- **Rescaled modified Helmholtz eigenfunction equation**:
`Δ (sphericalHelmholtzScaled N lam) x = lam ^ 2 * sphericalHelmholtzScaled N lam x`. -/
theorem laplacian_sphericalHelmholtzScaled (N : ℕ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    Δ (sphericalHelmholtzScaled N lam) x = lam ^ 2 * sphericalHelmholtzScaled N lam x := by
  change Δ (fun y ↦ sphericalHelmholtz N (lam • y)) x = _
  rw [laplacian_comp_smul_right lam (sphericalHelmholtz N)]
  exact congrArg (lam ^ 2 * ·) (laplacian_sphericalHelmholtz N (lam • x))

end AnalyticAndPDE

/-! ### Codimension-1 polar-slice integral representation (`N ≥ 2`) -/

section PolarSlice

private lemma inv_beta_half_eq_sphere_ratio {N : ℕ} (hN : 2 ≤ N) :
    (ProbabilityTheory.beta (1 / 2) (((N : ℝ) - 1) / 2))⁻¹ =
      (volume : Measure (EuclideanSpace ℝ (Fin (N - 1)))).toSphere.real Set.univ /
        (volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere.real Set.univ := by
  have hN_ge : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have hadd : ((N : ℝ) - 1) / 2 + 1 / 2 = (N : ℝ) / 2 := by ring
  have hS1 : (volume : Measure (EuclideanSpace ℝ (Fin (N - 1)))).toSphere.real Set.univ =
      2 * Real.pi ^ (((N : ℝ) - 1) / 2) / Real.Gamma (((N : ℝ) - 1) / 2) := by
    rw [measureReal_def, toSphere_volume_apply_univ, finrank_euclideanSpace_fin, hcast,
      ENNReal.toReal_ofReal (div_nonneg (mul_nonneg zero_le_two
        (Real.rpow_nonneg Real.pi_pos.le _)) (Real.Gamma_pos_of_pos (by linarith)).le)]
  have hS2 : (volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere.real Set.univ =
      2 * Real.pi ^ ((N : ℝ) / 2) / Real.Gamma ((N : ℝ) / 2) := by
    rw [measureReal_def, toSphere_volume_apply_univ, finrank_euclideanSpace_fin,
      ENNReal.toReal_ofReal (div_nonneg (mul_nonneg zero_le_two
        (Real.rpow_nonneg Real.pi_pos.le _)) (Real.Gamma_pos_of_pos (by linarith)).le)]
  have hpi : Real.pi ^ ((N : ℝ) / 2) = Real.pi ^ (((N : ℝ) - 1) / 2) * √Real.pi := by
    rw [← hadd, Real.rpow_add Real.pi_pos, Real.sqrt_eq_rpow]
  rw [hS1, hS2, ProbabilityTheory.beta, Real.Gamma_one_half_eq, add_comm (1 / 2 : ℝ), hadd, hpi]
  have h1 : Real.Gamma (((N : ℝ) - 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h2 : Real.Gamma ((N : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h3 : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have h4 : Real.pi ^ (((N : ℝ) - 1) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  field_simp

/-- **Codimension-1 polar-slice integral representation** of `sphericalHelmholtz` for `N ≥ 2`. -/
theorem sphericalHelmholtz_eq_polarSlice_integral {N : ℕ} (hN : 2 ≤ N)
    (x : EuclideanSpace ℝ (Fin N)) :
    sphericalHelmholtz N x =
      ((volume : Measure (EuclideanSpace ℝ (Fin (N - 1)))).toSphere.real Set.univ /
        (volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere.real Set.univ) *
        ∫ t in (-1 : ℝ)..1,
          Real.exp (‖x‖ * t) * (1 - t ^ 2) ^ (((N : ℝ) - 3) / 2) := by
  let a : ℝ := ((N : ℝ) - 1) / 2
  have hN_ge : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have ha : 0 < a := by dsimp [a]; linarith
  have hbeta_map := Probability.map_inner_uniformSphereMeasure
    (by simpa [finrank_euclideanSpace_fin] using hN :
      2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin N))) x
  simp only [finrank_euclideanSpace_fin] at hbeta_map
  have hphi_beta : sphericalHelmholtz N x =
      ∫ y : ℝ, Real.exp (‖x‖ * (-1 + 2 * y)) ∂ProbabilityTheory.betaMeasure a a := by
    rw [sphericalHelmholtz_eq_integral_uniformSphereMeasure,
      ← integral_map (f := Real.exp) (by fun_prop) (by fun_prop), hbeta_map,
      integral_map (by fun_prop) (by fun_prop)]
  rw [hphi_beta, Probability.integral_betaMeasure_eq_one_div_beta_smul ha ha, one_div, smul_eq_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hsub : (∫ y in (0 : ℝ)..1,
      (y ^ (a - 1) * (1 - y) ^ (a - 1)) * Real.exp (‖x‖ * (-1 + 2 * y))) =
      (2 : ℝ)⁻¹ * ∫ t in (-1 : ℝ)..1,
        ((1 + t) / 2) ^ (a - 1) * ((1 - t) / 2) ^ (a - 1) * Real.exp (‖x‖ * t) := by
    have hcomp := intervalIntegral.integral_comp_mul_add
      (f := fun t : ℝ ↦
        ((1 + t) / 2) ^ (a - 1) * ((1 - t) / 2) ^ (a - 1) * Real.exp (‖x‖ * t))
      (a := (0 : ℝ)) (b := 1) two_ne_zero (-1)
    norm_num at hcomp; rw [one_div] at hcomp; rw [← hcomp]
    exact intervalIntegral.integral_congr fun y _ ↦ by
      rw [show (1 - (2 * y + -1)) / 2 = 1 - y by ring, show 2 * y + -1 = -1 + 2 * y by ring]
  have hsimp : (∫ t in (-1 : ℝ)..1,
      ((1 + t) / 2) ^ (a - 1) * ((1 - t) / 2) ^ (a - 1) * Real.exp (‖x‖ * t)) =
      (4 : ℝ) ^ (-(a - 1)) * ∫ t in (-1 : ℝ)..1,
        Real.exp (‖x‖ * t) * (1 - t ^ 2) ^ (((N : ℝ) - 3) / 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    have h1t : 0 ≤ 1 + t := by linarith [ht.1]
    have ht1 : 0 ≤ 1 - t := by linarith [ht.2]
    have h4 : (4 : ℝ) ^ (-(a - 1)) = ((2 : ℝ) ^ (a - 1))⁻¹ * ((2 : ℝ) ^ (a - 1))⁻¹ := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.rpow_neg (by positivity),
        Real.mul_rpow zero_le_two zero_le_two, mul_inv]
    rw [Real.div_rpow h1t zero_le_two, Real.div_rpow ht1 zero_le_two,
      show (1 + t) ^ (a - 1) / 2 ^ (a - 1) * ((1 - t) ^ (a - 1) / 2 ^ (a - 1)) =
        (((2 : ℝ) ^ (a - 1))⁻¹ * ((2 : ℝ) ^ (a - 1))⁻¹) * ((1 + t) * (1 - t)) ^ (a - 1) by
          rw [Real.mul_rpow h1t ht1]; ring,
      ← h4, show (1 + t) * (1 - t) = 1 - t ^ 2 by ring,
      show a - 1 = ((N : ℝ) - 3) / 2 by dsimp [a]; ring]
    ring
  have h2pow : (2 : ℝ)⁻¹ * (4 : ℝ) ^ (-(a - 1)) = ((2 : ℝ) ^ (2 * a - 1))⁻¹ := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two,
      show (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-1 : ℝ) from (Real.rpow_neg_one 2).symm,
      ← Real.rpow_add two_pos, ← Real.rpow_neg zero_le_two]
    congr 1; ring
  simp_rw [smul_eq_mul, hsub, hsimp]
  rw [← mul_assoc, ← mul_assoc, mul_assoc (ProbabilityTheory.beta a a)⁻¹, h2pow,
    ← inv_beta_half_eq_sphere_ratio hN,
    ProbabilityTheory.beta_one_half_left_eq_two_rpow_mul_beta_self a, mul_inv]
  dsimp [a]; ring

/-- Rescaled codimension-1 polar-slice integral representation of `sphericalHelmholtzScaled` for
`N ≥ 2` and any `lam : ℝ`. -/
theorem sphericalHelmholtzScaled_eq_polarSlice_integral {N : ℕ} (hN : 2 ≤ N) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    sphericalHelmholtzScaled N lam x =
      ((volume : Measure (EuclideanSpace ℝ (Fin (N - 1)))).toSphere.real Set.univ /
        (volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere.real Set.univ) *
        ∫ t in (-1 : ℝ)..1,
          Real.exp (lam * ‖x‖ * t) * (1 - t ^ 2) ^ (((N : ℝ) - 3) / 2) := by
  rw [sphericalHelmholtzScaled_def, sphericalHelmholtz_eq_polarSlice_integral hN (lam • x),
    norm_smul, Real.norm_eq_abs]
  congr 1
  rcases le_or_gt 0 lam with hlam | hlam
  · rw [abs_of_nonneg hlam]
  · rw [abs_of_neg hlam]
    have hneg := intervalIntegral.integral_comp_neg
      (fun t : ℝ ↦ Real.exp (-lam * ‖x‖ * t) * (1 - t ^ 2) ^ (((N : ℝ) - 3) / 2))
      (a := -1) (b := 1)
    rw [neg_neg] at hneg; rw [← hneg]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      rw [neg_sq, show -lam * ‖x‖ * -t = lam * ‖x‖ * t by ring]

end PolarSlice

/-! ### Global two-sided Yordanov–Zhang asymptotic bounds (`N ≥ 1`) -/

section YordanovZhangBounds

private lemma rpow_neg_le_one {a x : ℝ} (ha : 0 ≤ a) (hx : 1 ≤ x) : x ^ (-a) ≤ 1 := by
  rw [Real.rpow_neg (by linarith)]
  exact inv_le_one_of_one_le₀ (Real.one_le_rpow hx ha)

private lemma one_le_two_rpow_mul_rpow_neg {a x : ℝ} (ha : 0 ≤ a) (hx0 : 0 < x)
    (hx2 : x ≤ 2) : 1 ≤ (2 : ℝ) ^ a * x ^ (-a) := by
  rw [Real.rpow_neg hx0.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hx0 a)]
  exact Real.rpow_le_rpow hx0.le hx2 ha

private lemma rpow_neg_le_two_rpow_mul {a x y : ℝ} (ha : 0 ≤ a) (hx : 0 < x) (hy : 0 < y)
    (h : y ≤ 2 * x) : x ^ (-a) ≤ (2 : ℝ) ^ a * y ^ (-a) := by
  have hle : y ^ a ≤ (2 : ℝ) ^ a * x ^ a := by
    rw [← Real.mul_rpow zero_le_two hx.le]; exact Real.rpow_le_rpow hy.le h ha
  rw [Real.rpow_neg hx.le, Real.rpow_neg hy.le, ← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ (Real.rpow_pos_of_pos hx a) (Real.rpow_pos_of_pos hy a)]
  linarith

private lemma pow_le_factorial_mul_exp {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ n ≤ (Nat.factorial n : ℝ) * Real.exp x :=
  ((div_le_iff₀ (by exact_mod_cast Nat.factorial_pos n : (0 : ℝ) < _)).mp
    (Real.pow_div_factorial_le_exp x hx n)).trans_eq (mul_comm _ _)

private lemma intervalIntegrable_polarSlice_kernel {N : ℕ} (hN : 2 ≤ N) (r : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ Real.exp (r * t) * (1 - t ^ 2) ^ (((N : ℝ) - 3) / 2))
      volume (-1) 1 := by
  set m : ℝ := ((N : ℝ) - 3) / 2
  have hN_ge : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hm : -1 < m := by dsimp [m]; linarith
  have hhalf : ∀ s : ℝ,
      IntervalIntegrable (fun t : ℝ ↦ Real.exp (s * t) * (1 - t ^ 2) ^ m) volume 0 1 := fun s ↦ by
    have h0 := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hm).comp_sub_left 1
    norm_num at h0
    have hcont : ContinuousOn (fun t : ℝ ↦ Real.exp (s * t) * (1 + t) ^ m) (uIcc 0 1) :=
      (Continuous.continuousOn (by fun_prop)).mul <|
        ContinuousOn.rpow_const (Continuous.continuousOn (by fun_prop)) fun t ht ↦ by
          rw [uIcc_of_le zero_le_one] at ht; left; linarith [ht.1]
    refine (h0.symm.continuousOn_mul hcont).congr_ae <|
      (ae_restrict_iff' measurableSet_uIoc).mpr <| ae_of_all _ fun t ht ↦ ?_
    dsimp only; rw [uIoc_of_le zero_le_one] at ht
    rw [show (1 - t ^ 2 : ℝ) = (1 + t) * (1 - t) by ring,
      Real.mul_rpow (by linarith [ht.1]) (by linarith [ht.2])]; ring
  have hL : IntervalIntegrable (fun t : ℝ ↦ Real.exp (r * t) * (1 - t ^ 2) ^ m) volume (-1) 0 := by
    have hneg := (IntervalIntegrable.iff_comp_neg).mp (hhalf (-r))
    rw [neg_zero] at hneg
    exact hneg.symm.congr_ae <| ae_of_all _ fun t ↦ by
      dsimp only; rw [neg_sq, show -r * -t = r * t by ring]
  exact hL.trans (hhalf r)

/-- **Global two-sided Yordanov–Zhang asymptotic bounds** for `sphericalHelmholtz` in every
positive dimension `N ≥ 1`. -/
theorem exists_sphericalHelmholtz_bounds {N : ℕ} (hN : 0 < N) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ x : EuclideanSpace ℝ (Fin N),
      C₁ * (1 + ‖x‖) ^ (-((N : ℝ) - 1) / 2) * Real.exp ‖x‖ ≤ sphericalHelmholtz N x ∧
      sphericalHelmholtz N x ≤ C₂ * (1 + ‖x‖) ^ (-((N : ℝ) - 1) / 2) * Real.exp ‖x‖ := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hN) with rfl | hN2
  · refine ⟨(2 : ℝ)⁻¹, 1, by norm_num, by norm_num, fun x ↦ ?_⟩
    have hnorm : ‖x‖ = |x 0| := by rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
    have hcosh : sphericalHelmholtz 1 x = (Real.exp |x 0| + Real.exp (-|x 0|)) / 2 := by
      rw [sphericalHelmholtz_dim_one_eq_add_exp_div_two]
      rcases le_or_gt 0 (x 0) with hx | hx
      · rw [abs_of_nonneg hx]
      · rw [abs_of_neg hx, neg_neg, add_comm]
    norm_num [hnorm, hcosh]
    exact ⟨by linarith [Real.exp_pos (-|x 0|)],
      by linarith [Real.exp_le_exp.mpr (by linarith [abs_nonneg (x 0)] : -|x 0| ≤ |x 0|)]⟩
  have hN_ge : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  set m : ℝ := ((N : ℝ) - 3) / 2
  set a : ℝ := ((N : ℝ) - 1) / 2
  set K : ℝ := (volume : Measure (EuclideanSpace ℝ (Fin (N - 1)))).toSphere.real Set.univ /
    (volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere.real Set.univ
  have ha : 0 < a := by dsimp [a]; linarith
  have hm : -1 < m := by dsimp [m]; linarith
  have hK_I0 : K * ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ m = 1 := by
    simpa [sphericalHelmholtz_zero hN, K, m] using
      (sphericalHelmholtz_eq_polarSlice_integral hN2 0).symm
  have hK_pos : 0 < K := lt_of_le_of_ne (by dsimp [K]; positivity) fun h0 ↦ by
    rw [← h0, zero_mul] at hK_I0; norm_num at hK_I0
  set c_lo : ℝ := min 1 ((2 : ℝ) ^ m)
  set c_hi : ℝ := max 1 ((2 : ℝ) ^ m)
  have hc_lo : 0 < c_lo := lt_min one_pos (Real.rpow_pos_of_pos two_pos m)
  have hc_hi : 0 < c_hi := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hΓ : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  set C₁ : ℝ := min (Real.exp (-1)) (K * Real.exp (-1) * c_lo * a⁻¹)
  set C₂ : ℝ := (2 : ℝ) ^ a * (Nat.factorial N : ℝ) + K * c_hi * Real.Gamma a * (2 : ℝ) ^ a
  refine ⟨C₁, C₂, lt_min (Real.exp_pos _) (by positivity), by positivity, fun x ↦ ?_⟩
  set r : ℝ := ‖x‖
  have hr_nn : 0 ≤ r := norm_nonneg x
  have h1r : 0 < 1 + r := by linarith
  rw [show -((N : ℝ) - 1) / 2 = -a by dsimp [a]; ring]
  rcases le_or_gt r 1 with hr1 | hr1
  · constructor
    · calc C₁ * (1 + r) ^ (-a) * Real.exp r
          ≤ Real.exp (-1) * 1 * Real.exp 1 := mul_le_mul (mul_le_mul (min_le_left _ _)
              (rpow_neg_le_one ha.le (by linarith)) (by positivity) (Real.exp_pos _).le)
              (Real.exp_le_exp.mpr hr1) (Real.exp_pos _).le (by positivity)
        _ = 1 := by rw [mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
        _ ≤ sphericalHelmholtz N x := one_le_sphericalHelmholtz hN x
    · have hC₂_ge : (2 : ℝ) ^ a ≤ C₂ := by
        have h1 : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ a * (Nat.factorial N : ℝ) :=
          le_mul_of_one_le_right (by positivity) (by exact_mod_cast Nat.factorial_pos N)
        have h2 : 0 ≤ K * c_hi * Real.Gamma a * (2 : ℝ) ^ a := by positivity
        linarith
      calc sphericalHelmholtz N x ≤ 1 * Real.exp r := by
            rw [one_mul]; exact sphericalHelmholtz_le_exp_norm N x
        _ ≤ ((2 : ℝ) ^ a * (1 + r) ^ (-a)) * Real.exp r := mul_le_mul_of_nonneg_right
              (one_le_two_rpow_mul_rpow_neg ha.le h1r (by linarith)) (Real.exp_pos _).le
        _ ≤ C₂ * (1 + r) ^ (-a) * Real.exp r := by gcongr
  · have hr : 0 < r := by linarith
    let g (t : ℝ) : ℝ := Real.exp (r * t) * (1 - t ^ 2) ^ m
    have hint_all : IntervalIntegrable g volume (-1) 1 := intervalIntegrable_polarSlice_kernel hN2 r
    rw [sphericalHelmholtz_eq_polarSlice_integral hN2 x]
    change _ ≤ K * ∫ t in (-1 : ℝ)..1, g t ∧ K * ∫ t in (-1 : ℝ)..1, g t ≤ _
    constructor
    · set b : ℝ := 1 - r⁻¹
      have hb_nn : 0 ≤ b := by dsimp [b]; linarith [inv_le_one_of_one_le₀ hr1.le]
      have hb_lt : b < 1 := by dsimp [b]; linarith [inv_pos.mpr hr]
      have hb_mem : b ∈ uIcc (-1 : ℝ) 1 := by
        rw [uIcc_of_le (by norm_num)]; exact ⟨by linarith, hb_lt.le⟩
      have hint_L := hint_all.mono_set (uIcc_subset_uIcc left_mem_uIcc hb_mem)
      have hint_R := hint_all.mono_set (uIcc_subset_uIcc hb_mem right_mem_uIcc)
      have hL_nn : 0 ≤ ∫ t in (-1 : ℝ)..b, g t :=
        intervalIntegral.integral_nonneg (by linarith) fun t ht ↦
          mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by nlinarith [ht.1, ht.2, hb_lt]) m)
      have hpow_int : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ m) volume b 1 := by
        simpa [sub_sub_cancel] using
          ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1 - b) hm).comp_sub_left
            1).symm
      have hR_lb : Real.exp (-1) * Real.exp r * c_lo * (∫ t in b..1, (1 - t) ^ m) ≤
          ∫ t in b..1, g t := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hb_lt.le (hpow_int.const_mul _) hint_R
          fun t ht ↦ ?_
        have hclo : c_lo ≤ (1 + t) ^ m := by
          rcases le_or_gt 0 m with hm0 | hm0
          · exact (min_le_left _ _).trans (Real.one_le_rpow (by linarith [ht.1, hb_nn]) hm0)
          · exact (min_le_right _ _).trans
              (Real.rpow_le_rpow_of_nonpos (by linarith [ht.1, hb_nn]) (by linarith [ht.2]) hm0.le)
        have hexp : Real.exp (-1) * Real.exp r ≤ Real.exp (r * t) := by
          rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
          have hrb : r * b = r - 1 := by dsimp [b]; field_simp [hr.ne']
          linarith [mul_le_mul_of_nonneg_left ht.1 hr.le]
        dsimp only [g]
        rw [show (1 - t ^ 2 : ℝ) = (1 + t) * (1 - t) by ring,
          Real.mul_rpow (by linarith [ht.1, hb_nn]) (by linarith [ht.2])]
        have hmul := mul_le_mul hexp hclo hc_lo.le (Real.exp_pos _).le
        nlinarith [Real.rpow_nonneg (by linarith [ht.2] : 0 ≤ 1 - t) m]
      have hval : ∫ t in b..1, (1 - t) ^ m = a⁻¹ * r ^ (-a) := by
        rw [intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ s ^ m) (1 : ℝ), sub_self,
          show (1 : ℝ) - b = r⁻¹ by dsimp [b]; ring, integral_rpow (Or.inl hm),
          Real.zero_rpow (by linarith : m + 1 ≠ 0), sub_zero, show m + 1 = a by dsimp [m, a]; ring,
          Real.inv_rpow hr.le, ← Real.rpow_neg hr.le, div_eq_inv_mul]
      have hr_pow : (1 + r) ^ (-a) ≤ r ^ (-a) :=
        Real.rpow_le_rpow_of_nonpos hr (by linarith) (by linarith)
      calc C₁ * (1 + r) ^ (-a) * Real.exp r
          ≤ (K * Real.exp (-1) * c_lo * a⁻¹) * r ^ (-a) * Real.exp r := by
            gcongr; exact min_le_right _ _
        _ = K * (Real.exp (-1) * Real.exp r * c_lo * (∫ t in b..1, (1 - t) ^ m)) := by
            rw [hval]; ring
        _ ≤ K * ∫ t in b..1, g t := by gcongr
        _ ≤ K * ∫ t in (-1 : ℝ)..1, g t := by
            rw [← intervalIntegral.integral_add_adjacent_intervals hint_L hint_R]; nlinarith
    · have h0_mem : (0 : ℝ) ∈ uIcc (-1 : ℝ) 1 := by rw [uIcc_of_le (by norm_num)]; norm_num
      have hint_L := hint_all.mono_set (uIcc_subset_uIcc left_mem_uIcc h0_mem)
      have hint_R := hint_all.mono_set (uIcc_subset_uIcc h0_mem right_mem_uIcc)
      have hint0 : IntervalIntegrable (fun t : ℝ ↦ (1 - t ^ 2) ^ m) volume (-1) 1 := by
        simpa using intervalIntegrable_polarSlice_kernel hN2 0
      have hL_ub : K * ∫ t in (-1 : ℝ)..0, g t ≤ 1 := by
        have h1 := intervalIntegral.integral_mono_on (by norm_num) hint_L
          (hint0.mono_set (uIcc_subset_uIcc left_mem_uIcc h0_mem)) fun t ht ↦
          mul_le_of_le_one_left (Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) m)
            (Real.exp_le_one_iff.mpr (by nlinarith [ht.2]))
        have hR0 : 0 ≤ ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ m :=
          intervalIntegral.integral_nonneg zero_le_one fun t ht ↦
            Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) m
        have h2 : ∫ t in (-1 : ℝ)..0, (1 - t ^ 2) ^ m ≤ ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ m := by
          rw [← intervalIntegral.integral_add_adjacent_intervals
            (hint0.mono_set (uIcc_subset_uIcc left_mem_uIcc h0_mem))
            (hint0.mono_set (uIcc_subset_uIcc h0_mem right_mem_uIcc))]; linarith
        exact (mul_le_mul_of_nonneg_left (h1.trans h2) hK_pos.le).trans_eq hK_I0
      have h1_le : 1 ≤ ((2 : ℝ) ^ a * (Nat.factorial N : ℝ)) * (1 + r) ^ (-a) * Real.exp r := by
        rw [Real.rpow_neg h1r.le,
          show ((2 : ℝ) ^ a * (Nat.factorial N : ℝ)) * ((1 + r) ^ a)⁻¹ * Real.exp r =
            ((2 : ℝ) ^ a * (Nat.factorial N : ℝ) * Real.exp r) / (1 + r) ^ a by ring,
          one_le_div (Real.rpow_pos_of_pos h1r a)]
        calc (1 + r) ^ a ≤ (2 * r) ^ a := Real.rpow_le_rpow h1r.le (by linarith) ha.le
          _ = (2 : ℝ) ^ a * r ^ a := Real.mul_rpow zero_le_two hr.le
          _ ≤ (2 : ℝ) ^ a * r ^ (N : ℝ) := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hr1.le (by dsimp [a]; linarith)) (by positivity)
          _ = (2 : ℝ) ^ a * r ^ N := by rw [Real.rpow_natCast]
          _ ≤ (2 : ℝ) ^ a * ((Nat.factorial N : ℝ) * Real.exp r) := by
              gcongr; exact pow_le_factorial_mul_exp hr_nn N
          _ = (2 : ℝ) ^ a * (Nat.factorial N : ℝ) * Real.exp r := by ring
      have hR_ub : K * ∫ t in (0 : ℝ)..1, g t ≤
          (K * c_hi * Real.Gamma a * (2 : ℝ) ^ a) * (1 + r) ^ (-a) * Real.exp r := by
        have hint_e : IntervalIntegrable
            (fun t : ℝ ↦ Real.exp (-(r * (1 - t))) * (1 - t) ^ m) volume 0 1 := by
          have h0 :=
            (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hm).comp_sub_left 1
          norm_num at h0; exact h0.symm.continuousOn_mul (Continuous.continuousOn (by fun_prop))
        have hR1 : ∫ t in (0 : ℝ)..1, g t ≤
            (c_hi * Real.exp r) * ∫ t in (0 : ℝ)..1, Real.exp (-(r * (1 - t))) * (1 - t) ^ m := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on zero_le_one hint_R (hint_e.const_mul _)
            fun t ht ↦ ?_
          have hchi : (1 + t) ^ m ≤ c_hi := by
            rcases le_or_gt 0 m with hm0 | hm0
            · exact (Real.rpow_le_rpow (by linarith [ht.1]) (by linarith [ht.2]) hm0).trans
                (le_max_right _ _)
            · exact (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [ht.1]) hm0.le).trans
                (le_max_left _ _)
          dsimp only [g]
          rw [show Real.exp (r * t) = Real.exp r * Real.exp (-(r * (1 - t))) by
              rw [← Real.exp_add]; congr 1; ring,
            show (1 - t ^ 2 : ℝ) = (1 + t) * (1 - t) by ring,
            Real.mul_rpow (by linarith [ht.1]) (by linarith [ht.2])]
          have hnn : 0 ≤ Real.exp (-(r * (1 - t))) * (1 - t) ^ m :=
            mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by linarith [ht.2]) m)
          have hle : Real.exp r * (1 + t) ^ m ≤ c_hi * Real.exp r := by nlinarith [Real.exp_pos r]
          calc Real.exp r * Real.exp (-(r * (1 - t))) * ((1 + t) ^ m * (1 - t) ^ m)
              = (Real.exp r * (1 + t) ^ m) * (Real.exp (-(r * (1 - t))) * (1 - t) ^ m) := by ring
            _ ≤ (c_hi * Real.exp r) * (Real.exp (-(r * (1 - t))) * (1 - t) ^ m) := by gcongr
        have hR2 : ∫ t in (0 : ℝ)..1, Real.exp (-(r * (1 - t))) * (1 - t) ^ m ≤
            r ^ (-a) * Real.Gamma a := by
          rw [intervalIntegral.integral_comp_sub_left
              (fun s : ℝ ↦ Real.exp (-(r * s)) * s ^ m) (1 : ℝ), sub_self, sub_zero,
            intervalIntegral.integral_of_le zero_le_one,
            setIntegral_congr_fun measurableSet_Ioc (fun s _ ↦ by
              rw [show m = a - 1 by dsimp [a, m]; ring, mul_comm])]
          refine (setIntegral_mono_set (integrableOn_rpow_mul_exp_neg_mul_Ioi ha hr)
            ((ae_restrict_iff' measurableSet_Ioi).mpr <| ae_of_all _ fun s (hs : 0 < s) ↦
              mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_pos _).le)
            (Eventually.of_forall fun s (hs : s ∈ Ioc (0 : ℝ) 1) ↦ hs.1)).trans_eq ?_
          rw [Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr, one_div,
            Real.inv_rpow hr.le, ← Real.rpow_neg hr.le]
        have hr2 := rpow_neg_le_two_rpow_mul ha.le hr h1r (by linarith)
        have hR_bd := hR1.trans (mul_le_mul_of_nonneg_left
          (hR2.trans (mul_le_mul_of_nonneg_right hr2 hΓ.le)) (by positivity))
        exact (mul_le_mul_of_nonneg_left hR_bd hK_pos.le).trans_eq (by ring)
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_L hint_R, mul_add]
      exact (add_le_add (hL_ub.trans h1_le) hR_ub).trans_eq (by dsimp [C₂]; ring)

/-- **Scaled global two-sided Yordanov–Zhang asymptotic bounds** for `sphericalHelmholtzScaled`
with uniform constants independent of `lam ≥ 0` and `x ∈ ℝ^N`. -/
theorem exists_sphericalHelmholtzScaled_bounds {N : ℕ} (hN : 0 < N) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ {lam : ℝ}, 0 ≤ lam →
      ∀ x : EuclideanSpace ℝ (Fin N),
        C₁ * (1 + lam * ‖x‖) ^ (-((N : ℝ) - 1) / 2) * Real.exp (lam * ‖x‖) ≤
          sphericalHelmholtzScaled N lam x ∧
        sphericalHelmholtzScaled N lam x ≤
          C₂ * (1 + lam * ‖x‖) ^ (-((N : ℝ) - 1) / 2) * Real.exp (lam * ‖x‖) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hbd⟩ := exists_sphericalHelmholtz_bounds hN
  refine ⟨C₁, C₂, hC₁, hC₂, fun {lam} hlam x ↦ ?_⟩
  simpa [sphericalHelmholtzScaled_def, norm_smul, Real.norm_of_nonneg hlam] using hbd (lam • x)

end YordanovZhangBounds

/-! ### Scaled ball `L^θ` integral estimates -/

section BallIntegralEstimates

private lemma exists_integral_pow_mul_one_add_rpow_neg_mul_exp_le {N : ℕ} (hN : 0 < N)
    {α θ : ℝ} (hα : 0 ≤ α) (hθ : 0 < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : ℝ, 0 ≤ S →
      ∫ s in (0 : ℝ)..S, s ^ (N - 1) * (1 + s) ^ (-α) * Real.exp (θ * s) ≤
        C * S ^ (N - 1) * (1 + S) ^ (-α) * Real.exp (θ * S) := by
  set k : ℕ := ⌈α⌉₊ + 1
  have hk_ge : 1 + α ≤ (k : ℝ) := by push_cast [k]; linarith [Nat.le_ceil α]
  set C_s : ℝ := (2 : ℝ) ^ α / (N : ℝ)
  set C_t : ℝ := (2 : ℝ) ^ α * θ⁻¹
  set C_h : ℝ := (2 : ℝ) ^ α * (Nat.factorial k : ℝ) / (θ / 2) ^ k
  set C : ℝ := max C_s (C_t + C_h)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let f (s : ℝ) : ℝ := s ^ (N - 1) * (1 + s) ^ (-α) * Real.exp (θ * s)
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun S hS ↦ ?_⟩
  rw [show C * S ^ (N - 1) * (1 + S) ^ (-α) * Real.exp (θ * S) = C * f S by dsimp [f]; ring]
  change ∫ s in (0 : ℝ)..S, f s ≤ C * f S
  have hint : IntervalIntegrable f volume 0 S := ContinuousOn.intervalIntegrable <|
    ((Continuous.continuousOn (by fun_prop)).mul
      (ContinuousOn.rpow_const (Continuous.continuousOn (by fun_prop)) fun s hs ↦ by
        rw [uIcc_of_le hS] at hs; left; linarith [hs.1])).mul
      (Continuous.continuousOn (by fun_prop))
  have hf_nn : 0 ≤ f S := mul_nonneg (mul_nonneg (pow_nonneg hS _)
    (Real.rpow_nonneg (by linarith) _)) (Real.exp_pos _).le
  rcases le_or_gt S 1 with hS1 | hS1
  · have h1 : ∫ s in (0 : ℝ)..S, f s ≤ Real.exp (θ * S) * ∫ s in (0 : ℝ)..S, s ^ (N - 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hS hint
        ((Continuous.intervalIntegrable (by fun_prop) 0 S).const_mul _) fun s hs ↦ ?_
      have hs1 : 0 ≤ s ^ (N - 1) := pow_nonneg hs.1 _
      have hmul := mul_le_mul_of_nonneg_left
        (rpow_neg_le_one hα (x := 1 + s) (by linarith [hs.1])) hs1
      exact (mul_le_mul hmul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hθ.le))
        (Real.exp_pos _).le (by linarith)).trans_eq (by ring)
    rw [integral_pow, Nat.sub_add_cancel hN, zero_pow hN.ne', sub_zero,
      Nat.cast_sub hN, Nat.cast_one, sub_add_cancel] at h1
    have hSN : S ^ N ≤ S ^ (N - 1) := by
      rw [show S ^ N = S * S ^ (N - 1) by conv_lhs => rw [← Nat.sub_add_cancel hN, pow_succ']]
      exact mul_le_of_le_one_left (pow_nonneg hS _) hS1
    have h2a := one_le_two_rpow_mul_rpow_neg hα (by linarith : (0 : ℝ) < 1 + S) (by linarith)
    have hstep0 := h1.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hSN hN_pos.le) (Real.exp_pos _).le)
    calc ∫ s in (0 : ℝ)..S, f s ≤ 1 * (S ^ (N - 1) / (N : ℝ)) * Real.exp (θ * S) := by linarith
      _ ≤ ((2 : ℝ) ^ α * (1 + S) ^ (-α)) * (S ^ (N - 1) / (N : ℝ)) * Real.exp (θ * S) := by gcongr
      _ = C_s * f S := by dsimp [C_s, f]; ring
      _ ≤ C * f S := mul_le_mul_of_nonneg_right (le_max_left _ _) hf_nn
  · have hS_pos : 0 < S := by linarith
    have hmid : S / 2 ∈ uIcc (0 : ℝ) S := by rw [uIcc_of_le hS]; exact ⟨by linarith, by linarith⟩
    have hint_L := hint.mono_set (uIcc_subset_uIcc left_mem_uIcc hmid)
    have hint_R := hint.mono_set (uIcc_subset_uIcc hmid right_mem_uIcc)
    have hR_ub : ∫ s in (S / 2)..S, f s ≤ C_t * f S := by
      have h1 : ∫ s in (S / 2)..S, f s ≤
          (S ^ (N - 1) * ((2 : ℝ) ^ α * (1 + S) ^ (-α))) * ∫ s in (S / 2)..S, Real.exp (θ * s) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on (by linarith) hint_R
          ((Continuous.intervalIntegrable (by fun_prop) (S / 2) S).const_mul _) fun s hs ↦
          mul_le_mul_of_nonneg_right
            (mul_le_mul (pow_le_pow_left₀ (by linarith [hs.1]) hs.2 _)
              (rpow_neg_le_two_rpow_mul hα (by linarith [hs.1]) (by linarith) (by linarith [hs.1]))
              (Real.rpow_nonneg (by linarith [hs.1]) _) (pow_nonneg hS _)) (Real.exp_pos _).le
      have hexp : ∫ s in (S / 2)..S, Real.exp (θ * s) ≤ θ⁻¹ * Real.exp (θ * S) := by
        rw [intervalIntegral.integral_comp_mul_left Real.exp hθ.ne', integral_exp, smul_eq_mul]
        nlinarith [inv_pos.mpr hθ, Real.exp_pos (θ * (S / 2))]
      exact (h1.trans (mul_le_mul_of_nonneg_left hexp (by positivity))).trans_eq
        (by dsimp [C_t, f]; ring)
    have hL_ub : ∫ s in (0 : ℝ)..(S / 2), f s ≤ C_h * f S := by
      have h1 : ∫ s in (0 : ℝ)..(S / 2), f s ≤
          S ^ (N - 1) * ((S / 2) * Real.exp (θ * (S / 2))) := by
        rw [show S ^ (N - 1) * ((S / 2) * Real.exp (θ * (S / 2))) =
            ∫ _ in (0 : ℝ)..(S / 2), (S ^ (N - 1) * Real.exp (θ * (S / 2))) by simp [smul_eq_mul]]
        refine intervalIntegral.integral_mono_on (by linarith) hint_L intervalIntegrable_const
          fun s hs ↦ ?_
        have hmul := mul_le_mul (pow_le_pow_left₀ hs.1 (by linarith [hs.2]) (N - 1))
          (rpow_neg_le_one hα (x := 1 + s) (by linarith [hs.1]))
          (Real.rpow_nonneg (by linarith [hs.1] : (0 : ℝ) ≤ 1 + s) _) (pow_nonneg hS (N - 1))
        exact (mul_le_mul hmul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hθ.le))
          (Real.exp_pos _).le (by positivity)).trans_eq (by ring)
      have habsorb :
          (S / 2) * Real.exp (θ * (S / 2)) ≤ C_h * (1 + S) ^ (-α) * Real.exp (θ * S) := by
        have hSk : S ^ k ≤ ((Nat.factorial k : ℝ) / (θ / 2) ^ k) * Real.exp (θ * (S / 2)) := by
          have hfac := pow_le_factorial_mul_exp (by positivity : 0 ≤ (θ / 2) * S) k
          rw [mul_pow, show (θ / 2) * S = θ * (S / 2) by ring] at hfac
          rw [show (Nat.factorial k : ℝ) / (θ / 2) ^ k * Real.exp (θ * (S / 2)) =
              ((Nat.factorial k : ℝ) * Real.exp (θ * (S / 2))) / (θ / 2) ^ k by ring,
            le_div_iff₀ (by positivity : 0 < (θ / 2) ^ k)]
          linarith
        have h1S : (S / 2) * (1 + S) ^ α ≤ (2 : ℝ) ^ α * S ^ k := by
          calc (S / 2) * (1 + S) ^ α ≤ S * (2 * S) ^ α := mul_le_mul (by linarith)
                (Real.rpow_le_rpow (by linarith) (by linarith) hα) (by positivity) hS
            _ = (2 : ℝ) ^ α * S ^ (1 + α) := by
                rw [Real.mul_rpow zero_le_two hS, Real.rpow_add hS_pos, Real.rpow_one]; ring
            _ ≤ (2 : ℝ) ^ α * S ^ (k : ℝ) := mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hS1.le hk_ge) (by positivity)
            _ = (2 : ℝ) ^ α * S ^ k := by rw [Real.rpow_natCast]
        have hexp_sq : Real.exp (θ * (S / 2)) * Real.exp (θ * (S / 2)) = Real.exp (θ * S) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [Real.rpow_neg (by linarith),
          show C_h * ((1 + S) ^ α)⁻¹ * Real.exp (θ * S) =
            (C_h * Real.exp (θ * S)) / (1 + S) ^ α by ring,
          le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) α)]
        calc (S / 2) * Real.exp (θ * (S / 2)) * (1 + S) ^ α
            = ((S / 2) * (1 + S) ^ α) * Real.exp (θ * (S / 2)) := by ring
          _ ≤ ((2 : ℝ) ^ α * (((Nat.factorial k : ℝ) / (θ / 2) ^ k) *
                Real.exp (θ * (S / 2)))) * Real.exp (θ * (S / 2)) :=
              mul_le_mul_of_nonneg_right
                (h1S.trans (mul_le_mul_of_nonneg_left hSk (by positivity))) (Real.exp_pos _).le
          _ = C_h * Real.exp (θ * S) := by rw [← hexp_sq]; dsimp [C_h]; ring
      exact (h1.trans (mul_le_mul_of_nonneg_left habsorb (pow_nonneg hS _))).trans_eq
        (by dsimp [f]; ring)
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_L hint_R]
    exact (add_le_add hL_ub hR_ub).trans
      (by linarith [mul_le_mul_of_nonneg_right (le_max_right C_s (C_t + C_h)) hf_nn])

/-- Continuity and local integrability of `(sphericalHelmholtzScaled N lam) ^ θ` on any closed ball
for `N ≥ 1`. -/
theorem integrableOn_sphericalHelmholtzScaled_rpow {N : ℕ} (hN : 0 < N) (lam θ R : ℝ) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin N) ↦ (sphericalHelmholtzScaled N lam x) ^ θ)
      (closedBall 0 R) :=
  (((contDiff_sphericalHelmholtzScaled N lam (n := 0)).continuous).rpow_const fun x ↦
    Or.inl (sphericalHelmholtzScaled_pos hN lam x).ne').continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R)

/-- **Scale-invariant closed-ball `L^θ` integral bound** for `sphericalHelmholtzScaled`: for
`N ≥ 1` and `θ > 0`, there exists `C > 0` depending only on `(N, θ)` such that for all `lam > 0`
and `R ≥ 0`, `∫_{closedBall 0 R} φ_λ^θ ≤ C λ⁻¹ R^(N-1) (1 + λ R)^(-(N-1)θ/2) exp (θ λ R)`. -/
theorem exists_integral_closedBall_sphericalHelmholtzScaled_rpow_le_scaleInvariant
    {N : ℕ} (hN : 0 < N) {θ : ℝ} (hθ : 0 < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {lam R : ℝ}, 0 < lam → 0 ≤ R →
      ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin N)) R,
        (sphericalHelmholtzScaled N lam x) ^ θ ≤
        C * lam⁻¹ * R ^ (N - 1) * (1 + lam * R) ^ (-((N : ℝ) - 1) / 2 * θ) *
          Real.exp (θ * lam * R) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  set α : ℝ := ((N : ℝ) - 1) / 2 * θ
  have hα : 0 ≤ α :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hN)) zero_le_two) hθ.le
  obtain ⟨_, C₂, _, hC₂, hbd⟩ := exists_sphericalHelmholtzScaled_bounds hN
  obtain ⟨C₀, hC₀, h1d⟩ := exists_integral_pow_mul_one_add_rpow_neg_mul_exp_le hN hα hθ
  set S_area : ℝ := (volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere.real univ
  have hS_pos : 0 < S_area := by
    dsimp [S_area]
    rw [measureReal_def, toSphere_volume_apply_univ, finrank_euclideanSpace_fin,
      ENNReal.toReal_ofReal (by positivity)]
    have := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (N : ℝ) / 2); positivity
  refine ⟨S_area * C₂ ^ θ * C₀, by positivity, fun {lam R} hlam hR ↦ ?_⟩
  rw [setIntegral_congr_set (Measure.addHaar_closedBall_ae_eq_ball
    (mu := (volume : Measure (EuclideanSpace ℝ (Fin N)))) 0 R)]
  let g : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
    C₂ ^ θ * (1 + lam * ‖x‖) ^ (-α) * Real.exp (θ * lam * ‖x‖)
  have hint_ball := (integrableOn_sphericalHelmholtzScaled_rpow hN lam θ R).mono_set
    ball_subset_closedBall
  have hg_cont : Continuous g :=
    (continuous_const.mul ((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin N) ↦
      1 + lam * ‖x‖).rpow_const fun x ↦ Or.inl (by nlinarith [norm_nonneg x]))).mul (by fun_prop)
  have hg_int : IntegrableOn g (ball 0 R) :=
    (hg_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
      ball_subset_closedBall
  have hmono : (∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) R,
      (sphericalHelmholtzScaled N lam x) ^ θ) ≤ ∫ x in ball 0 R, g x := by
    refine setIntegral_mono_on hint_ball hg_int measurableSet_ball fun x _ ↦ ?_
    have h1x : 0 ≤ 1 + lam * ‖x‖ := by nlinarith [norm_nonneg x]
    have hprod_nn : 0 ≤ C₂ * (1 + lam * ‖x‖) ^ (-((N : ℝ) - 1) / 2) :=
      mul_nonneg hC₂.le (Real.rpow_nonneg h1x _)
    calc (sphericalHelmholtzScaled N lam x) ^ θ
        ≤ (C₂ * (1 + lam * ‖x‖) ^ (-((N : ℝ) - 1) / 2) * Real.exp (lam * ‖x‖)) ^ θ :=
          Real.rpow_le_rpow (sphericalHelmholtzScaled_nonneg N lam x) (hbd hlam.le x).2 hθ.le
      _ = g x := by
          dsimp only [g]
          rw [Real.mul_rpow hprod_nn (Real.exp_pos _).le,
            Real.mul_rpow hC₂.le (Real.rpow_nonneg h1x _), ← Real.rpow_mul h1x, ← Real.exp_mul,
            show -((N : ℝ) - 1) / 2 * θ = -α by dsimp [α]; ring,
            show lam * ‖x‖ * θ = θ * lam * ‖x‖ by ring]
  have hpolar : (∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) R, g x) =
      (S_area * C₂ ^ θ) * ∫ r in (0 : ℝ)..R,
        r ^ (N - 1) * (1 + lam * r) ^ (-α) * Real.exp (θ * lam * r) := by
    rw [setIntegral_ball_zero_eq_integral_Ioo hg_int, finrank_euclideanSpace_fin,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hR] at hr
    have hconst : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        g (r • (u : EuclideanSpace ℝ (Fin N))) =
          C₂ ^ θ * (1 + lam * r) ^ (-α) * Real.exp (θ * lam * r) := fun u ↦ by
      simp only [g, norm_smul, Real.norm_of_nonneg hr.1, norm_eq_of_mem_sphere u, mul_one]
    simp_rw [hconst, integral_const, smul_eq_mul]; dsimp only [S_area]; ring
  have hsub : (∫ r in (0 : ℝ)..R, r ^ (N - 1) * (1 + lam * r) ^ (-α) * Real.exp (θ * lam * r)) =
      (lam ^ N)⁻¹ * ∫ s in (0 : ℝ)..(lam * R),
        s ^ (N - 1) * (1 + s) ^ (-α) * Real.exp (θ * s) := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun s : ℝ ↦ s ^ (N - 1) * (1 + s) ^ (-α) * Real.exp (θ * s))
      (a := (0 : ℝ)) (b := R) hlam.ne'
    rw [mul_zero, smul_eq_mul] at hcomp
    have hrew : (∫ r in (0 : ℝ)..R,
        (lam * r) ^ (N - 1) * (1 + lam * r) ^ (-α) * Real.exp (θ * (lam * r))) =
        lam ^ (N - 1) * ∫ r in (0 : ℝ)..R,
          r ^ (N - 1) * (1 + lam * r) ^ (-α) * Real.exp (θ * lam * r) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun r _ ↦ by rw [mul_pow, mul_assoc θ lam r]; ring
    rw [hrew] at hcomp
    have hlamN : lam ^ N = lam * lam ^ (N - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hN, pow_succ']
    rw [← inv_mul_cancel_left₀ (pow_ne_zero (N - 1) hlam.ne') (∫ r in (0 : ℝ)..R, _), hcomp,
      hlamN, mul_inv, ← mul_assoc, mul_comm (lam ^ (N - 1))⁻¹]
  have hlamN : (lam ^ N)⁻¹ * (lam * R) ^ (N - 1) = lam⁻¹ * R ^ (N - 1) := by
    rw [show lam ^ N = lam * lam ^ (N - 1) by conv_lhs => rw [← Nat.sub_add_cancel hN, pow_succ'],
      mul_pow, mul_inv]; field_simp [hlam.ne']
  calc (∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) R, (sphericalHelmholtzScaled N lam x) ^ θ)
      ≤ (S_area * C₂ ^ θ) * ((lam ^ N)⁻¹ *
          (C₀ * (lam * R) ^ (N - 1) * (1 + lam * R) ^ (-α) * Real.exp (θ * (lam * R)))) := by
        refine hmono.trans ?_; rw [hpolar, hsub]; gcongr
        exact h1d (lam * R) (mul_nonneg hlam.le hR)
    _ = (S_area * C₂ ^ θ * C₀) * ((lam ^ N)⁻¹ * (lam * R) ^ (N - 1)) *
          (1 + lam * R) ^ (-((N : ℝ) - 1) / 2 * θ) * Real.exp (θ * lam * R) := by
        rw [show -((N : ℝ) - 1) / 2 * θ = -α by dsimp [α]; ring, mul_assoc θ lam R]; ring
    _ = (S_area * C₂ ^ θ * C₀) * lam⁻¹ * R ^ (N - 1) *
          (1 + lam * R) ^ (-((N : ℝ) - 1) / 2 * θ) * Real.exp (θ * lam * R) := by
        rw [hlamN]; ring

/-- **Scale-invariant open-ball `L^θ` integral bound** for `sphericalHelmholtzScaled`. -/
theorem exists_integral_ball_sphericalHelmholtzScaled_rpow_le_scaleInvariant
    {N : ℕ} (hN : 0 < N) {θ : ℝ} (hθ : 0 < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {lam R : ℝ}, 0 < lam → 0 ≤ R →
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) R,
        (sphericalHelmholtzScaled N lam x) ^ θ ≤
        C * lam⁻¹ * R ^ (N - 1) * (1 + lam * R) ^ (-((N : ℝ) - 1) / 2 * θ) *
          Real.exp (θ * lam * R) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨C, hC, hbd⟩ :=
    exists_integral_closedBall_sphericalHelmholtzScaled_rpow_le_scaleInvariant hN hθ
  exact ⟨C, hC, fun {lam R} hlam hR ↦ by
    rw [← setIntegral_congr_set (Measure.addHaar_closedBall_ae_eq_ball
      (mu := (volume : Measure (EuclideanSpace ℝ (Fin N)))) 0 R)]
    exact hbd hlam hR⟩

/-- **Closed-ball `L^θ` integral bound** for `lam ∈ (0, 1)` and all `R ≥ 0`. -/
theorem exists_integral_closedBall_sphericalHelmholtzScaled_rpow_le
    {N : ℕ} (hN : 0 < N) {θ : ℝ} (hθ : 0 < θ) :
    ∃ C : ℝ, 1 < C ∧ ∀ {lam R : ℝ}, lam ∈ Ioo 0 1 → 0 ≤ R →
      ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin N)) R,
        (sphericalHelmholtzScaled N lam x) ^ θ ≤
        C * lam ^ (-((N : ℝ) - 1) / 2 * θ - 1) *
          (1 + R) ^ ((N : ℝ) - 1 - ((N : ℝ) - 1) / 2 * θ) *
          Real.exp (θ * lam * R) := by
  obtain ⟨C₀, hC₀, hbd⟩ :=
    exists_integral_closedBall_sphericalHelmholtzScaled_rpow_le_scaleInvariant hN hθ
  refine ⟨max 2 C₀, lt_of_lt_of_le one_lt_two (le_max_left _ _), fun {lam R} hlam hR ↦ ?_⟩
  set α : ℝ := ((N : ℝ) - 1) / 2 * θ
  have hα : 0 ≤ α :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hN)) zero_le_two) hθ.le
  have h1R : 0 < 1 + R := by linarith
  have hRpow : R ^ (N - 1) ≤ (1 + R) ^ ((N : ℝ) - 1) := by
    calc R ^ (N - 1) ≤ (1 + R) ^ (N - 1) := pow_le_pow_left₀ hR (by linarith) _
      _ = (1 + R) ^ ((N : ℝ) - 1) := by rw [← Real.rpow_natCast, Nat.cast_sub hN, Nat.cast_one]
  have h1lamR : (1 + lam * R) ^ (-α) ≤ lam ^ (-α) * (1 + R) ^ (-α) := by
    rw [← Real.mul_rpow hlam.1.le h1R.le]
    exact Real.rpow_le_rpow_of_nonpos (mul_pos hlam.1 h1R) (by nlinarith [hlam.2])
      (neg_nonpos.mpr hα)
  have hlam_exp : lam⁻¹ * lam ^ (-α) = lam ^ (-((N : ℝ) - 1) / 2 * θ - 1) := by
    rw [← Real.rpow_neg_one lam, ← Real.rpow_add hlam.1]; congr 1; dsimp [α]; ring
  have h1R_exp : (1 + R) ^ ((N : ℝ) - 1) * (1 + R) ^ (-α) =
      (1 + R) ^ ((N : ℝ) - 1 - ((N : ℝ) - 1) / 2 * θ) := by
    rw [← Real.rpow_add h1R]; congr 1
  have h1lr_nn : 0 ≤ (1 + lam * R) ^ (-α) := Real.rpow_nonneg (by nlinarith [hlam.1]) _
  calc ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin N)) R, (sphericalHelmholtzScaled N lam x) ^ θ
      ≤ C₀ * lam⁻¹ * R ^ (N - 1) * (1 + lam * R) ^ (-((N : ℝ) - 1) / 2 * θ) *
          Real.exp (θ * lam * R) := hbd hlam.1 hR
    _ ≤ max 2 C₀ * lam⁻¹ * (1 + R) ^ ((N : ℝ) - 1) * (lam ^ (-α) * (1 + R) ^ (-α)) *
          Real.exp (θ * lam * R) := by
        have hlam_pos : 0 < lam := hlam.1
        rw [show -((N : ℝ) - 1) / 2 * θ = -α by dsimp [α]; ring]
        gcongr
        exact le_max_right (2 : ℝ) C₀
    _ = max 2 C₀ * lam ^ (-((N : ℝ) - 1) / 2 * θ - 1) *
          (1 + R) ^ ((N : ℝ) - 1 - ((N : ℝ) - 1) / 2 * θ) * Real.exp (θ * lam * R) := by
        rw [← hlam_exp, ← h1R_exp]; ring

/-- **Open-ball `L^θ` integral bound** for `lam ∈ (0, 1)` and all `R ≥ 0`. -/
theorem exists_integral_ball_sphericalHelmholtzScaled_rpow_le
    {N : ℕ} (hN : 0 < N) {θ : ℝ} (hθ : 0 < θ) :
    ∃ C : ℝ, 1 < C ∧ ∀ {lam R : ℝ}, lam ∈ Ioo 0 1 → 0 ≤ R →
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) R,
        (sphericalHelmholtzScaled N lam x) ^ θ ≤
        C * lam ^ (-((N : ℝ) - 1) / 2 * θ - 1) *
          (1 + R) ^ ((N : ℝ) - 1 - ((N : ℝ) - 1) / 2 * θ) *
          Real.exp (θ * lam * R) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨C, hC, hbd⟩ := exists_integral_closedBall_sphericalHelmholtzScaled_rpow_le hN hθ
  exact ⟨C, hC, fun {lam R} hlam hR ↦ by
    rw [← setIntegral_congr_set (Measure.addHaar_closedBall_ae_eq_ball
      (mu := (volume : Measure (EuclideanSpace ℝ (Fin N)))) 0 R)]
    exact hbd hlam hR⟩

/-- **Large-radius open-ball `L^θ` integral bound**: for `0 < N`, `1 < θ`, and `lam ∈ (0, 1)`,
there exists a radius threshold `R₀ > 0` above which the open-ball `L^θ` integral of
`sphericalHelmholtzScaled N lam` is bounded by the asymptotic power-exponential weight. -/
theorem exists_radius_integral_ball_sphericalHelmholtzScaled_rpow_le
    {N : ℕ} (hN : 0 < N) {θ : ℝ} (hθ : 1 < θ) :
    ∃ C : ℝ, 1 < C ∧ ∀ {lam : ℝ}, lam ∈ Ioo 0 1 →
      ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ {R : ℝ}, R₀ ≤ R →
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) R,
          (sphericalHelmholtzScaled N lam x) ^ θ ≤
          C * lam ^ (-((N : ℝ) - 1) / 2 * θ - 1) *
            (1 + R) ^ ((N : ℝ) - 1 - ((N : ℝ) - 1) / 2 * θ) *
            Real.exp (θ * lam * R) := by
  obtain ⟨C, hC, hbd⟩ :=
    exists_integral_ball_sphericalHelmholtzScaled_rpow_le hN (zero_lt_one.trans hθ)
  exact ⟨C, hC, fun hlam ↦ ⟨1, one_pos, fun hR ↦ hbd hlam (zero_le_one.trans hR)⟩⟩

end BallIntegralEstimates

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity witness in dimension `N = 1`: `sphericalHelmholtz 1 e₀ = cosh 1 > 1`. -/
theorem sphericalHelmholtz_dim_one_witness :
    sphericalHelmholtz 1 (EuclideanSpace.single 0 1) = Real.cosh 1 ∧
      1 < sphericalHelmholtz 1 (EuclideanSpace.single 0 1) := by
  have heq : sphericalHelmholtz 1 (EuclideanSpace.single 0 1) = Real.cosh 1 := by
    rw [sphericalHelmholtz_dim_one]; simp
  refine ⟨heq, ?_⟩
  rw [heq, Real.cosh_eq]
  linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0), Real.exp_pos (-1)]

/-- Non-vacuity witness in dimension `N = 3` at the origin: `φ(0) = 1` and `Δ φ(0) = 1`. -/
theorem sphericalHelmholtz_dim_three_zero_witness :
    sphericalHelmholtz 3 0 = 1 ∧ Δ (sphericalHelmholtz 3) 0 = 1 :=
  ⟨sphericalHelmholtz_zero (by norm_num), by
    rw [laplacian_sphericalHelmholtz, sphericalHelmholtz_zero (by norm_num)]⟩

/-- Omitting the spherical surface-area normalization factor `|S^{N-2}| / |S^{N-1}|` in the
polar-slice integral fails at `N = 3`, `lam = 1`, `x = 0`, where `φ₁(0) = 1 ≠ 2 = ∫_{-1}^1 1 dt`. -/
theorem not_sphericalHelmholtz_eq_unnormalized_polarSlice :
    sphericalHelmholtzScaled 3 1 0 ≠
      ∫ t in (-1 : ℝ)..1,
        (1 - t ^ 2) ^ (((3 : ℝ) - 3) / 2) *
          Real.exp (t * 1 * ‖(0 : EuclideanSpace ℝ (Fin 3))‖) := by
  rw [sphericalHelmholtzScaled_zero_arg (by norm_num)]; norm_num

/-- Replacing `sphericalHelmholtzScaled N lam x` by the unscaled `sphericalHelmholtz N x` on the
right-hand side of `Δ φ_λ(x) = λ² φ_λ(x)` fails at `N = 1`, `lam = 2`, `x = e₀`, where
`4 cosh 2 ≠ 4 cosh 1`. -/
theorem not_laplacian_sphericalHelmholtzScaled_eq_sq_mul_sphericalHelmholtz :
    Δ (sphericalHelmholtzScaled 1 2) (EuclideanSpace.single 0 1) ≠
      (2 : ℝ) ^ 2 * sphericalHelmholtz 1 (EuclideanSpace.single 0 1) := by
  rw [laplacian_sphericalHelmholtzScaled, sphericalHelmholtzScaled_def,
    sphericalHelmholtz_dim_one, sphericalHelmholtz_dim_one]
  simp only [PiLp.smul_apply, smul_eq_mul]
  rw [show (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1 by simp, mul_one]
  intro h
  have hcosh : Real.cosh 2 = Real.cosh 1 := by linarith
  rw [Real.cosh_eq, Real.cosh_eq] at hcosh
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have hm1 : Real.exp (-1) = Real.exp (-2) * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have hpos : 0 < (Real.exp 1 - Real.exp (-2)) * (Real.exp 1 - 1) :=
    mul_pos (by linarith [Real.exp_lt_exp.mpr (by norm_num : (-2 : ℝ) < 1)])
      (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
  linarith

end Witnesses

end TauCeti
