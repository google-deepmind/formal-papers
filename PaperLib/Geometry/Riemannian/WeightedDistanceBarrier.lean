/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.BishopGromov
public import PaperLib.Geometry.DifferentialGeometry.BakryEmery
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Manifold.Riemannian.Basic

import PaperLib.Geometry.Riemannian.BusemannFunction
import PaperLib.Geometry.Riemannian.IndexForm
import PaperLib.Geometry.Riemannian.SecondVariation
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.Riemannian.FirstVariation.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity

/-!
# Calabi Smooth Distance Barriers under Bakry–Émery Ricci Lower Bounds

Constructs cut-locus-free `C^∞` upper support functions (Calabi barriers) for the Riemannian
distance function `x ↦ dist x₀ x` at any point `p ≠ x₀` on a complete boundaryless smooth
Riemannian manifold `(M, g)` with `C²` weight `φ : M → ℝ` satisfying the synthetic
`m`-Bakry–Émery Ricci lower bound `Ric_φ^{m - n} ≥ -K g` (`K ≥ 0`, `m ≥ n = dim M`).

Following Calabi's second-variation barrier method adapted with the optimal hyperbolic comparison
profile `χ(t) = sinh(√κ (r₀ - t)) / sinh(√κ r₀)` (`κ = K / (m - 1)` when `K > 0` and `m > 1`, or
`1 - t / r₀` when `K = 0`), the barrier is defined by rescaled geodesic-variation energy around
a minimizing geodesic from `p` to `x₀`. This avoids cut-locus regularity hypotheses while yielding
the sharp weighted Laplacian bound:

* `Geometry.Riemannian.exists_smooth_upperBarrier_dist_of_bakryEmeryRicciDim_ge` and
  `Geometry.Riemannian.exists_smooth_upperBarrier_dist_of_bakryEmeryRicciDim_ge_on_closedBall`:
  sharp model-cotangent bound
  `Δ_φ g(p) ≤ (if m = 1 then 0 else (m - 1) * modelCotangent (-K / (m - 1)) (dist x₀ p))`.
* `Geometry.Riemannian.exists_smooth_upperBarrier_dist_add_sqrt_of_bakryEmeryRicciDim_ge` and
  `exists_smooth_upperBarrier_dist_add_sqrt_of_bakryEmeryRicciDim_ge_on_closedBall`:
  elementary algebraic bound `Δ_φ g(p) ≤ (m - 1) / dist x₀ p + √((m - 1) * K)`.
* `Geometry.Riemannian.exists_smooth_upperBarrier_dist_euclidean_witness` and
  `Geometry.Riemannian.not_exists_smooth_upperBarrier_dist_lt_euclidean`:
  concrete positive and negative sharpness witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `Geometry.Riemannian.exists_smooth_upperBarrier_dist_of_bakryEmeryRicciDim_ge`
* `Geometry.Riemannian.exists_smooth_upperBarrier_dist_of_bakryEmeryRicciDim_ge_on_closedBall`
* `Geometry.Riemannian.exists_smooth_upperBarrier_dist_add_sqrt_of_bakryEmeryRicciDim_ge`
* `exists_smooth_upperBarrier_dist_add_sqrt_of_bakryEmeryRicciDim_ge_on_closedBall`
* `Geometry.Riemannian.exists_smooth_upperBarrier_dist_euclidean_witness`
* `Geometry.Riemannian.not_exists_smooth_upperBarrier_dist_lt_euclidean`

## References

* Jia-Yong Wu, *Gradient estimates for a nonlinear diffusion equation on complete manifolds*,
  arXiv:1003.2670 (2010) (source licensed under CC BY 3.0).
-/

public noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set
open TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Gradient InnerProductSpace Manifold RealInnerProductSpace Topology

namespace Geometry.Riemannian

/-! ### 1. Hyperbolic cotangent upper bound and model comparison profile -/

section HyperbolicComparisonHelpers

private theorem modelCotangent_zero_left' (r : ℝ) : modelCotangent 0 r = r⁻¹ := by
  change modelCosine 0 r / modelSine 0 r = r⁻¹
  rw [modelCosine_zero_left, modelSine_zero_left, one_div]

private theorem modelCotangent_of_neg' {κ : ℝ} (hκ : κ < 0) (r : ℝ) :
    modelCotangent κ r =
      Real.sqrt (-κ) * (Real.cosh (Real.sqrt (-κ) * r) / Real.sinh (Real.sqrt (-κ) * r)) := by
  have hcot : modelCotangent κ r = modelCosine κ r / modelSine κ r := rfl
  have hcos : modelCosine κ r = Real.cosh (Real.sqrt (-κ) * r) := by
    change (if 0 < κ then Real.cos (Real.sqrt κ * r)
      else if κ < 0 then Real.cosh (Real.sqrt (-κ) * r) else 1) = _
    simp only [hκ, hκ.not_gt, ↓reduceIte]
  rw [hcot, hcos, modelSine_of_neg hκ r, div_div_eq_mul_div, mul_comm, mul_div_assoc]

private theorem mul_cosh_le_one_add_mul_sinh {x : ℝ} (hx : 0 ≤ x) :
    x * Real.cosh x ≤ (1 + x) * Real.sinh x := by
  let g : ℝ → ℝ := fun t ↦ (1 + t) * Real.sinh t - t * Real.cosh t
  have hg_d : ∀ t : ℝ, HasDerivAt g (t * (Real.cosh t - Real.sinh t) + Real.sinh t) t := by
    intro t
    have h1 : HasDerivAt (fun s ↦ (1 + s) * Real.sinh s)
        (1 * Real.sinh t + (1 + t) * Real.cosh t) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s) (0 + 1) t :=
        (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t)
      exact (hlin.fun_mul (Real.hasDerivAt_sinh t)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s ↦ s * Real.cosh s)
        (1 * Real.cosh t + t * Real.sinh t) t :=
      (hasDerivAt_id' t).fun_mul (Real.hasDerivAt_cosh t)
    exact (h1.sub h2).congr_deriv (by ring)
  have hg_nn : 0 ≤ g x := by
    have hmono : MonotoneOn g (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hg_d t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg_d t).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [(hg_d t).deriv]
        have ht0 : 0 ≤ t := interior_subset ht
        have hcs : 0 ≤ Real.cosh t - Real.sinh t := by
          rw [Real.cosh_eq, Real.sinh_eq]
          ring_nf
          exact (Real.exp_pos (-t)).le
        have hs : 0 ≤ Real.sinh t := Real.sinh_nonneg_iff.mpr ht0
        exact add_nonneg (mul_nonneg ht0 hcs) hs
    have hg0 : g 0 = 0 := by simp [g]
    simpa [hg0] using hmono (mem_Ici.mpr le_rfl) hx hx
  dsimp only [g] at hg_nn
  linarith

private theorem modelCotangent_neg_le_inv_add_sqrt {κ r : ℝ} (hκ : 0 ≤ κ) (hr : 0 < r) :
    modelCotangent (-κ) r ≤ r⁻¹ + Real.sqrt κ := by
  rcases hκ.eq_or_lt with rfl | hκ_pos
  · rw [neg_zero, Real.sqrt_zero, add_zero, modelCotangent_zero_left']
  · have hneg : -κ < 0 := neg_lt_zero.mpr hκ_pos
    rw [modelCotangent_of_neg' hneg, neg_neg]
    set a : ℝ := Real.sqrt κ
    have ha : 0 < a := Real.sqrt_pos.mpr hκ_pos
    have hsinh : 0 < Real.sinh (a * r) := Real.sinh_pos_iff.mpr (mul_pos ha hr)
    have hmul : a * r * Real.cosh (a * r) ≤ (1 + a * r) * Real.sinh (a * r) :=
      mul_cosh_le_one_add_mul_sinh (mul_nonneg ha.le hr.le)
    have hdiv : a * (Real.cosh (a * r) / Real.sinh (a * r)) ≤ (1 + a * r) / r := by
      rw [mul_div_assoc', div_le_div_iff₀ hsinh hr]
      nlinarith
    have hrhs : (1 + a * r) / r = r⁻¹ + a := by
      field_simp [hr.ne']
    exact hdiv.trans_eq hrhs

private theorem exists_barrierProfile {m K r₀ : ℝ} (hm1 : 1 ≤ m) (hK : 0 ≤ K) (hr₀ : 0 < r₀) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ χ 0 = 1 ∧ χ r₀ = 0 ∧
      ∫ t in (0 : ℝ)..r₀, ((m - 1) * deriv χ t ^ 2 + K * χ t ^ 2) =
        if m = 1 then (if K = 0 then 0 else K * r₀ / 3)
        else (m - 1) * modelCotangent (-K / (m - 1)) r₀ := by
  by_cases hcond : K = 0 ∨ m = 1
  · refine ⟨fun t ↦ 1 - t / r₀, contDiff_const.sub (contDiff_id.div_const r₀),
      by simp, by simp [div_self hr₀.ne'], ?_⟩
    have hderiv : ∀ t : ℝ, deriv (fun s ↦ 1 - s / r₀) t = -(1 / r₀) := fun t ↦ by
      have hd : HasDerivAt (fun s : ℝ ↦ 1 - s / r₀) (-(1 / r₀)) t := by
        simpa only [zero_sub] using
          (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id' t).div_const r₀)
      exact hd.deriv
    simp_rw [hderiv]
    have hconst_int : ∫ _t in (0 : ℝ)..r₀, (m - 1) * (-(1 / r₀)) ^ 2 = (m - 1) / r₀ := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      field_simp [hr₀.ne']
    have hpoly_int : ∫ t in (0 : ℝ)..r₀, K * (1 - t / r₀) ^ 2 = K * r₀ / 3 := by
      let F : ℝ → ℝ := fun t ↦ -K * r₀ / 3 * (1 - t / r₀) ^ 3
      have hFd : ∀ t ∈ uIcc 0 r₀, HasDerivAt F (K * (1 - t / r₀) ^ 2) t := fun t _ ↦ by
        have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s / r₀) (-r₀⁻¹) t := by
          simpa only [zero_sub, one_div] using
            (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id' t).div_const r₀)
        have hpow := ((hlin.pow 3).const_mul (-K * r₀ / 3))
        refine hpow.congr_deriv ?_
        calc (-K * r₀ / 3) * ((3 : ℕ) * (1 - t / r₀) ^ (3 - 1) * -r₀⁻¹)
            = K * (r₀ * r₀⁻¹) * (1 - t / r₀) ^ 2 := by norm_num; ring
          _ = K * (1 - t / r₀) ^ 2 := by rw [mul_inv_cancel₀ hr₀.ne', mul_one]
      have hint : IntervalIntegrable (fun t ↦ K * (1 - t / r₀) ^ 2) volume 0 r₀ :=
        (continuous_const.mul ((continuous_const.sub (continuous_id.div_const r₀)).pow 2))
          |>.intervalIntegrable 0 r₀
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFd hint]
      simp [F, div_self hr₀.ne']
      ring
    have hint1 : IntervalIntegrable (fun _t : ℝ ↦ (m - 1) * (-(1 / r₀)) ^ 2) volume 0 r₀ :=
      intervalIntegrable_const
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ K * (1 - t / r₀) ^ 2) volume 0 r₀ :=
      (continuous_const.mul ((continuous_const.sub (continuous_id.div_const r₀)).pow 2))
        |>.intervalIntegrable 0 r₀
    have hsum : ∫ t in (0 : ℝ)..r₀, ((m - 1) * (-(1 / r₀)) ^ 2 + K * (1 - t / r₀) ^ 2) =
        (∫ _t in (0 : ℝ)..r₀, (m - 1) * (-(1 / r₀)) ^ 2) +
          ∫ t in (0 : ℝ)..r₀, K * (1 - t / r₀) ^ 2 := by
      simpa only [Pi.add_apply] using intervalIntegral.integral_add hint1 hint2
    rw [hsum, hconst_int, hpoly_int]
    rcases hcond with rfl | rfl
    · by_cases hm : m = 1
      · simp [hm]
      · simp [hm, modelCotangent_zero_left', div_eq_mul_inv]
    · by_cases hK0 : K = 0
      · simp [hK0]
      · simp [hK0]
  · push Not at hcond
    have hm_gt : 1 < m := lt_of_le_of_ne hm1 (Ne.symm hcond.2)
    have hK_pos : 0 < K := lt_of_le_of_ne hK (Ne.symm hcond.1)
    have hm1_pos : 0 < m - 1 := sub_pos.mpr hm_gt
    set κ : ℝ := K / (m - 1)
    have hκ_pos : 0 < κ := div_pos hK_pos hm1_pos
    set a : ℝ := Real.sqrt κ
    have ha_pos : 0 < a := Real.sqrt_pos.mpr hκ_pos
    have ha_sq : a ^ 2 = κ := Real.sq_sqrt hκ_pos.le
    set S₀ : ℝ := Real.sinh (a * r₀)
    have hS₀_pos : 0 < S₀ := Real.sinh_pos_iff.mpr (mul_pos ha_pos hr₀)
    let χ : ℝ → ℝ := fun t ↦ Real.sinh (a * (r₀ - t)) / S₀
    have hχ_sm : ContDiff ℝ ∞ χ :=
      (Real.contDiff_sinh.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))).div_const S₀
    have hχ_d : ∀ t : ℝ, HasDerivAt χ (-a * Real.cosh (a * (r₀ - t)) / S₀) t := fun t ↦ by
      have harg : HasDerivAt (fun s ↦ a * (r₀ - s)) (-a) t := by
        have := ((hasDerivAt_const t r₀).sub (hasDerivAt_id' t)).const_mul a
        simpa using this
      refine (((Real.hasDerivAt_sinh (a * (r₀ - t))).comp t harg).div_const S₀).congr_deriv ?_
      rw [mul_sub]
      ring
    have hχ'_d : ∀ t : ℝ, HasDerivAt (fun s ↦ deriv χ s) (κ * χ t) t := fun t ↦ by
      have heq : deriv χ = fun s ↦ -a * Real.cosh (a * (r₀ - s)) / S₀ :=
        funext fun s ↦ (hχ_d s).deriv
      rw [heq]
      have harg : HasDerivAt (fun s ↦ a * (r₀ - s)) (-a) t := by
        have := ((hasDerivAt_const t r₀).sub (hasDerivAt_id' t)).const_mul a
        simpa using this
      have hc := (((Real.hasDerivAt_cosh (a * (r₀ - t))).comp t harg).const_mul (-a)).div_const S₀
      refine hc.congr_deriv ?_
      dsimp only [χ]
      rw [show -a * (Real.sinh (a * (r₀ - t)) * -a) / S₀ = a ^ 2 * (Real.sinh (a * (r₀ - t)) / S₀)
        by ring, ha_sq]
    let F : ℝ → ℝ := fun t ↦ (m - 1) * (χ t * deriv χ t)
    have hFd : ∀ t ∈ uIcc 0 r₀,
        HasDerivAt F ((m - 1) * deriv χ t ^ 2 + K * χ t ^ 2) t := fun t _ ↦ by
      have h1 := ((hχ_d t).congr_deriv (hχ_d t).deriv.symm).mul (hχ'_d t)
      have h2 := h1.const_mul (m - 1)
      refine h2.congr_deriv ?_
      have hmK : (m - 1) * κ = K := mul_div_cancel₀ K hm1_pos.ne'
      calc (m - 1) * (deriv χ t * deriv χ t + χ t * (κ * χ t))
          = (m - 1) * deriv χ t ^ 2 + ((m - 1) * κ) * χ t ^ 2 := by ring
        _ = (m - 1) * deriv χ t ^ 2 + K * χ t ^ 2 := by rw [hmK]
    have hint : IntervalIntegrable
        (fun t ↦ (m - 1) * deriv χ t ^ 2 + K * χ t ^ 2) volume 0 r₀ :=
      ((continuous_const.mul ((hχ_sm.continuous_deriv (by simp)).pow 2)).add
        (continuous_const.mul (hχ_sm.continuous.pow 2))).intervalIntegrable 0 r₀
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hFd hint
    refine ⟨χ, hχ_sm, by simp [χ, S₀, div_self hS₀_pos.ne'], by simp [χ], ?_⟩
    rw [hFTC]
    simp only [hcond.2, ↓reduceIte]
    have hF_r : F r₀ = 0 := by simp [F, χ]
    have hF_0 : F 0 = -(m - 1) * (a * (Real.cosh (a * r₀) / S₀)) := by
      dsimp only [F]
      rw [show χ 0 = 1 by simp [χ, S₀, div_self hS₀_pos.ne'], (hχ_d 0).deriv]
      simp only [sub_zero]
      ring
    rw [hF_r, hF_0, neg_mul, sub_neg_eq_add, zero_add]
    have hneg_κ : -K / (m - 1) < 0 := by
      simpa only [neg_div] using neg_lt_zero.mpr hκ_pos
    rw [modelCotangent_of_neg' hneg_κ, show -(-K / (m - 1)) = κ by simp [κ, neg_div]]

end HyperbolicComparisonHelpers

/-! ### 2. Riemannian calculus helpers along a geodesic -/

section GeodesicBarrierHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private lemma exists_orthonormalBasis_extending_unit
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (u : V) (hu : ‖u‖ = 1) :
    ∃ (uFin : Finset V) (b : OrthonormalBasis uFin ℝ V) (i₀ : uFin), b i₀ = u := by
  classical
  have horth : Orthonormal ℝ ((↑) : ({u} : Set V) → V) := by
    rw [orthonormal_iff_ite]
    rintro ⟨a, ha⟩ ⟨c, hc⟩
    simp only [Set.mem_singleton_iff] at ha hc
    subst ha hc
    simp [hu]
  obtain ⟨uFin, b, hsub, hb⟩ := horth.exists_orthonormalBasis_extension
  exact ⟨uFin, b, ⟨u, hsub (Set.mem_singleton u)⟩, by simpa using congrFun hb ⟨u, hsub rfl⟩⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma curveVelocity_comp_affine
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (a c t : ℝ) :
    curveVelocity I (fun s : ℝ ↦ γ (a + c * s)) t = c • curveVelocity I γ (a + c * t) := by
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (a + c * t) :=
    (hγ (a + c * t)).mdifferentiableAt (by simp)
  let L : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) (a + c * t) :=
    c • ContinuousLinearMap.id ℝ ℝ
  have haff : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ ↦ a + c * s) t L := by
    refine hasMFDerivAt_iff_hasFDerivAt.mpr ?_
    have hd : HasDerivAt (fun s : ℝ ↦ a + c * s) c t := by
      simpa only [zero_add, mul_one] using
        (hasDerivAt_const t a).fun_add ((hasDerivAt_id' t).const_mul c)
    exact hd.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun x ↦ by simp [L, mul_comm])
  have hcomp := (hmd.hasMFDerivAt.comp t haff).mfderiv
  rw [curveVelocity_apply]
  change (mfderiv 𝓘(ℝ, ℝ) I (γ ∘ fun s : ℝ ↦ a + c * s) t) (1 : TangentSpace 𝓘(ℝ, ℝ) t) = _
  rw [hcomp, ContinuousLinearMap.comp_apply]
  have hL1 : L (1 : TangentSpace 𝓘(ℝ, ℝ) t) = c • (1 : TangentSpace 𝓘(ℝ, ℝ) (a + c * t)) := by
    change (c • ContinuousLinearMap.id ℝ ℝ) (1 : ℝ) = c • (1 : ℝ)
    simp
  rw [hL1, map_smul]
  exact congrArg (c • ·) (curveVelocity_apply (I := I) (γ := γ) (t := a + c * t)).symm

omit [I.Boundaryless] in
private lemma isGeodesicCurve_shift
    {σ : ℝ → M} (hσ : IsGeodesicCurve I σ) (t₀ : ℝ) :
    IsGeodesicCurve I (fun s : ℝ ↦ σ (t₀ + s)) := by
  have hσ_sm : ContMDiff 𝓘(ℝ, ℝ) I ∞ σ := hσ.contMDiff_infty
  have hσ_shift_sm : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun s : ℝ ↦ σ (t₀ + s)) :=
    hσ_sm.comp (contMDiff_const.add contMDiff_id)
  rw [isGeodesicCurve_iff]
  refine ⟨hσ_shift_sm.of_le (by simp), fun s ↦ ?_⟩
  rw [acceleration_def]
  let f : ℝ → ℝ := fun r ↦ t₀ + r
  have hvel_eq : ∀ r : ℝ, curveVelocity I (fun q ↦ σ (t₀ + q)) r = curveVelocity I σ (f r) :=
    fun r ↦ by
      have hv := curveVelocity_comp_affine hσ_sm t₀ 1 r
      have hfun : (fun s : ℝ ↦ σ (t₀ + 1 * s)) = fun q ↦ σ (t₀ + q) :=
        funext fun s ↦ by rw [one_mul]
      rw [hfun, one_smul, one_mul] at hv
      exact hv
  have hf_d : DifferentiableAt ℝ f s := ((hasDerivAt_id' s).const_add t₀).differentiableAt
  have hf_deriv : deriv f s = 1 := ((hasDerivAt_id' s).const_add t₀).deriv
  have hγ_d : DifferentiableAt ℝ (extChartAt I (σ (f s)) ∘ σ) (f s) :=
    mdifferentiableAt_iff_differentiableAt.mp
      (((contMDiffAt_extChartAt' (x := σ (f s)) (mem_chart_source H (σ (f s)))).comp (f s)
        (hσ_sm (f s))).mdifferentiableAt (by simp))
  have hV_d :
      DifferentiableAt ℝ (sectionCoord ℝ (F := E) σ (curveVelocity I σ) (σ (f s))) (f s) :=
    differentiableAt_sectionCoord_curveVelocity (I := I) (E := E) (γ := σ)
      (hσ_sm.of_le (by simp)).contMDiffOn isOpen_univ (mem_univ (f s))
  rw [alongCurve_congr (leviCivitaConnection I M) (fun q ↦ σ (t₀ + q))
      (curveVelocity I (fun q ↦ σ (t₀ + q))) (Filter.Eventually.of_forall hvel_eq)]
  change alongCurve (leviCivitaConnection I M) (σ ∘ f) (fun r ↦ curveVelocity I σ (f r)) s = 0
  rw [alongCurve_comp (leviCivitaConnection I M) σ (curveVelocity I σ) f hf_d hγ_d hV_d,
    hf_deriv, one_smul, ← acceleration_def, (isGeodesicCurve_iff.mp hσ).2 (f s)]

omit [I.Boundaryless] in
private lemma hasDerivAt_deriv_comp_geodesic_at
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 2 φ) {σ : ℝ → M} (hσ : IsGeodesicCurve I σ) (t : ℝ) :
    HasDerivAt (deriv (φ ∘ σ))
      (hessian I φ (σ t) (curveVelocity I σ t) (curveVelocity I σ t)) t := by
  have h0 : (fun s ↦ σ (t + s)) 0 = σ t := by simp
  have hshift := hasDerivAt_deriv_comp_geodesic_eq_hessian ((hφ (σ t)).contMDiffAt univ_mem)
    (isGeodesicCurve_shift hσ t) h0
  have hv : curveVelocity I (fun s ↦ σ (t + s)) 0 = curveVelocity I σ t := by
    have hv' := curveVelocity_comp_affine hσ.contMDiff_infty t 1 0
    have hfun : (fun s : ℝ ↦ σ (t + 1 * s)) = fun s ↦ σ (t + s) :=
      funext fun s ↦ by rw [one_mul]
    rw [hfun, one_smul, mul_zero, add_zero] at hv'
    exact hv'
  have hrec : ∀ (q : M) (hq : q = σ t) (v : TangentSpace I q) (w : TangentSpace I (σ t)),
      HEq v w → (hq ▸ v : TangentSpace I (σ t)) = w :=
    fun q hq v w h ↦ by subst hq; exact eq_of_heq h
  rw [hrec _ h0 _ _ (heq_of_eq hv)] at hshift
  have hder : deriv (φ ∘ fun s ↦ σ (t + s)) = fun s ↦ deriv (φ ∘ σ) (t + s) :=
    funext fun s ↦ deriv_comp_const_add (φ ∘ σ) t s
  rw [hder] at hshift
  have hg_inner : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := (hasDerivAt_id' t).sub_const t
  have hshift' : HasDerivAt (fun u : ℝ ↦ deriv (φ ∘ σ) (t + u))
      (hessian I φ (σ t) (curveVelocity I σ t) (curveVelocity I σ t)) ((fun s : ℝ ↦ s - t) t) := by
    simpa only [sub_self] using hshift
  have hcomp : HasDerivAt ((fun u : ℝ ↦ deriv (φ ∘ σ) (t + u)) ∘ (fun s : ℝ ↦ s - t))
      (hessian I φ (σ t) (curveVelocity I σ t) (curveVelocity I σ t) * 1) t :=
    HasDerivAt.comp t hshift' hg_inner
  refine hcomp.congr_deriv (mul_one _) |>.congr_of_eventuallyEq ?_
  filter_upwards with s
  simp [add_sub_cancel]

omit [I.Boundaryless] in
private lemma sum_erase_inner_curvatureTensor_eq_ricciTensor [T2Space M]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {q : M} {i₀ : ι} {v : TangentSpace I q}
    {e : ι → TangentSpace I q} (he : ∀ i j, inner ℝ (e i) (e j) = if i = j then 1 else 0)
    (hcard : Fintype.card ι = Module.finrank ℝ (TangentSpace I q))
    (he0 : e i₀ = v) :
    ∑ i ∈ Finset.univ.erase i₀,
        inner ℝ ((leviCivitaConnection I M).curvatureTensor q (e i) v v) (e i) =
      (leviCivitaConnection I M).ricciTensor q v v := by
  have _ : Nonempty ι := ⟨i₀⟩
  have horth : Orthonormal ℝ e := orthonormal_iff_ite.mpr he
  let b0 := basisOfLinearIndependentOfCardEqFinrank horth.linearIndependent hcard
  have hb0 : ∀ i, b0 i = e i := fun i ↦ by
    simp only [b0, coe_basisOfLinearIndependentOfCardEqFinrank]
  let bt : OrthonormalBasis ι ℝ (TangentSpace I q) :=
    b0.toOrthonormalBasis (by rwa [show (⇑b0 : ι → TangentSpace I q) = e from funext hb0])
  rw [(leviCivitaConnection I M).ricciTensor_eq_sum_inner q bt,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hbt : ∀ i, bt i = e i := fun i ↦ by rw [Basis.coe_toOrthonormalBasis, hb0]
  simp_rw [hbt, he0, (leviCivitaConnection I M).curvatureTensor_self, LinearMap.zero_apply,
    inner_zero_right, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm]

private lemma contDiff_intervalIntegral_univ {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {G : V × ℝ → ℝ} (hG : ContDiff ℝ ∞ G) {r : ℝ} (hr : 0 ≤ r) :
    ContDiff ℝ ∞ (fun v : V ↦ ∫ t in (0 : ℝ)..r, G (v, t)) := by
  let μ : Measure (Icc (0 : ℝ) r) := Measure.comap Subtype.val volume
  have hmeas_emb : MeasurableEmbedding (Subtype.val : Icc (0 : ℝ) r → ℝ) :=
    MeasurableEmbedding.subtypeVal measurableSet_Icc
  have hμ_fin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun _ hs ↦ hmeas_emb.measurableSet_image.mpr hs) _ MeasurableSet.univ,
      Set.image_univ, Subtype.range_coe_subtype]
    exact measure_Icc_lt_top
  have h1_int : Integrable (fun _ : Icc (0 : ℝ) r ↦ (1 : ℝ)) μ := integrable_const 1
  have hsm := TauCeti.contDiffOn_integral_smul_of_contDiffOn (μ := μ)
    (g := fun _ : Icc (0 : ℝ) r ↦ (1 : ℝ)) (ι := Subtype.val) (W := univ) (U := univ)
    (n := (⊤ : ℕ∞)) h1_int continuous_subtypeVal isOpen_univ hG.contDiffOn
    (fun _ _ _ ↦ mem_univ _)
  have hsm' : ContDiffOn ℝ ∞ (fun v : V ↦ ∫ t in (0 : ℝ)..r, G (v, t)) univ :=
    hsm.congr fun v _ ↦ by
      rw [intervalIntegral.integral_of_le hr, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← MeasureTheory.integral_subtype_comap measurableSet_Icc (fun t ↦ G (v, t))]
      simp only [μ, one_smul]
  exact contDiffOn_univ.mp hsm'

private lemma exists_parallelOrthonormalFrame_of_basis [T2Space M]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {σ : ℝ → M} {p : M}
    (hσ_geo : IsGeodesicCurve I σ) (hσ0 : σ 0 = p)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) :
    ∃ Eframe : ι → ∀ t, TangentSpace I (σ t),
      (∀ i, Eframe i 0 = (hσ0.symm ▸ b i : TangentSpace I (σ 0))) ∧
      (∀ i, ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
        (fun t ↦ TotalSpace.mk' E (σ t) (Eframe i t))) ∧
      (∀ i t, alongCurve (leviCivitaConnection I M) σ (Eframe i) t = 0) ∧
      (∀ i j t, inner ℝ (Eframe i t) (Eframe j t) = if i = j then 1 else 0) := by
  have hσ_smooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ σ := hσ_geo.contMDiff_infty
  have hpar_ex : ∀ i, ∃ W : ∀ t, TangentSpace I (σ t),
      W 0 = (hσ0.symm ▸ b i : TangentSpace I (σ 0)) ∧
      ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (σ t) (W t)) ∧
      (∀ t : ℝ, alongCurve (leviCivitaConnection I M) σ W t = 0) := fun i ↦ by
    obtain ⟨W, hW0, hWsm, hWpar, -⟩ :=
      hσ_geo.exists_parallelSection_univ 0 (hσ0.symm ▸ b i : TangentSpace I (σ 0))
    exact ⟨W, hW0, hWsm, hWpar⟩
  let Eframe : ι → ∀ t, TangentSpace I (σ t) := fun i ↦ (hpar_ex i).choose
  refine ⟨Eframe, fun i ↦ (hpar_ex i).choose_spec.1, fun i ↦ (hpar_ex i).choose_spec.2.1,
    fun i ↦ (hpar_ex i).choose_spec.2.2, fun i j t ↦ ?_⟩
  have hEf0 : ∀ k, Eframe k 0 = (hσ0.symm ▸ b k : TangentSpace I (σ 0)) :=
    fun k ↦ (hpar_ex k).choose_spec.1
  have hEf_sm : ∀ k, ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun s ↦ TotalSpace.mk' E (σ s) (Eframe k s)) :=
    fun k ↦ (hpar_ex k).choose_spec.2.1
  have hEf_par : ∀ k s, alongCurve (leviCivitaConnection I M) σ (Eframe k) s = 0 :=
    fun k ↦ (hpar_ex k).choose_spec.2.2
  have hconst :=
    (isMetricCompatible_leviCivitaConnection I).inner_eq_of_alongCurveWithin_eq_zero
      (s := univ) isPreconnected_univ
      (fun s _ ↦ ((hσ_smooth s).mdifferentiableAt (by simp)).mdifferentiableWithinAt)
      (fun s _ ↦ (differentiableAt_sectionCoord σ (Eframe i)
        ((hEf_sm i s).mdifferentiableAt (by simp))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)).differentiableWithinAt)
      (fun s _ ↦ (differentiableAt_sectionCoord σ (Eframe j)
        ((hEf_sm j s).mdifferentiableAt (by simp))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)).differentiableWithinAt)
      (fun s _ ↦ by rw [alongCurveWithin_univ]; exact hEf_par i s)
      (fun s _ ↦ by rw [alongCurveWithin_univ]; exact hEf_par j s)
      (mem_univ t) (mem_univ 0)
  rw [hconst, hEf0 i, hEf0 j]
  have hcast : ∀ (q : M) (hq : q = p) (x y : TangentSpace I p),
      inner ℝ (hq.symm ▸ x : TangentSpace I q) (hq.symm ▸ y : TangentSpace I q) =
        inner ℝ x y := by
    intro q hq x y; subst hq; rfl
  rw [hcast (σ 0) hσ0 (b i) (b j), orthonormal_iff_ite.mp b.orthonormal i j]

end GeodesicBarrierHelpers

/-! ### 3. Calabi smooth upper support barrier for `dist x₀` -/

section CalabiDistanceBarrier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

omit [I.Boundaryless] [IsRiemannianManifold I M] in
private lemma weighted_calabi_integral_bound
    {p : M} {u : TangentSpace I p} {φ g : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 2 φ)
    {m K r₀ : ℝ} (hr₀_pos : 0 < r₀) (hm : (Module.finrank ℝ E : ℝ) ≤ m)
    (hm_eq : (Module.finrank ℝ E : ℝ) = m → ∀ x : M, mgradient I φ x = 0)
    {σ : ℝ → M} (hσ_geo : IsGeodesicCurve I σ) (hσ_0 : σ 0 = p)
    (hσ_vel0 : curveVelocity I σ 0 = u) (hσ_speed : ∀ t : ℝ, ‖curveVelocity I σ t‖ = 1)
    (hRic : ∀ t ∈ Icc 0 r₀, ∀ (v : TangentSpace I (σ t)),
      -K * ‖v‖ ^ 2 ≤ bakryEmeryRicciDim I φ (m - (Module.finrank ℝ E : ℝ)) (σ t) v v)
    {uFin : Type*} [Fintype uFin] [DecidableEq uFin]
    (b : OrthonormalBasis uFin ℝ (TangentSpace I p)) (i₀ : uFin) (hb_i₀ : b i₀ = u)
    (hcard_uFin : Fintype.card uFin = Module.finrank ℝ (TangentSpace I p))
    (Eframe : uFin → ∀ t : ℝ, TangentSpace I (σ t))
    (hEf_sm : ∀ i : uFin, ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (σ t) (Eframe i t)))
    (hEf_inner : ∀ i j t, inner ℝ (Eframe i t) (Eframe j t) = if i = j then 1 else 0)
    (hEf_i₀ : ∀ t : ℝ, Eframe i₀ t = curveVelocity I σ t)
    {χ : ℝ → ℝ} (hχ_sm : ContDiff ℝ ∞ χ) (hχ0 : χ 0 = 1) (hχr₀ : χ r₀ = 0)
    (hχ_int : ∫ t in (0 : ℝ)..r₀, ((m - 1) * deriv χ t ^ 2 + K * χ t ^ 2) =
      (m - 1) * modelCotangent (-K / (m - 1)) r₀)
    (hgrad_eq : mgradient I g p = -b i₀)
    (hlap_eq : laplaceBeltrami I g p =
      ∑ i ∈ Finset.univ.erase i₀, ∫ t in (0 : ℝ)..r₀, (deriv χ t ^ 2 - χ t ^ 2 *
        inner ℝ ((leviCivitaConnection I M).curvatureTensor (σ t) (Eframe i t)
          (curveVelocity I σ t) (curveVelocity I σ t)) (Eframe i t))) :
    weightedLaplacian I φ g p ≤ (m - 1) * modelCotangent (-K / (m - 1)) r₀ := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have hσ_smooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ σ := hσ_geo.contMDiff_infty
  set rest : Finset uFin := Finset.univ.erase i₀
  let ψ : ℝ → ℝ := φ ∘ σ
  have hψ_c2 : ContDiff ℝ 2 ψ := by
    simpa only [contMDiff_iff_contDiff] using hφ.comp (hσ_smooth.of_le (by simp))
  have hψ_d : ∀ t : ℝ, deriv ψ t = inner ℝ (mgradient I φ (σ t)) (curveVelocity I σ t) :=
    fun t ↦ by
      have hmd_φ : HasMFDerivAt I 𝓘(ℝ) φ (σ t) (mfderiv I 𝓘(ℝ) φ (σ t)) :=
        ((hφ (σ t)).mdifferentiableAt two_ne_zero).hasMFDerivAt
      have hmd_σ : HasMFDerivAt 𝓘(ℝ, ℝ) I σ t (mfderiv 𝓘(ℝ, ℝ) I σ t) :=
        ((hσ_smooth t).mdifferentiableAt (by simp)).hasMFDerivAt
      have hcomp := hasMFDerivAt_iff_hasFDerivAt.mp (hmd_φ.comp t hmd_σ)
      have hd : HasDerivAt ψ (mvfderiv I φ (σ t) (curveVelocity I σ t)) t := by
        refine hasDerivAt_iff_hasFDerivAt.mpr
          (hcomp.congr_fderiv (ContinuousLinearMap.ext fun x : ℝ ↦ ?_))
        have h1 : (mfderiv 𝓘(ℝ, ℝ) I σ t) (x : TangentSpace 𝓘(ℝ, ℝ) t) =
            x • curveVelocity I σ t := by
          calc (mfderiv 𝓘(ℝ, ℝ) I σ t) (x : TangentSpace 𝓘(ℝ, ℝ) t)
              = (mfderiv 𝓘(ℝ, ℝ) I σ t) (x • (1 : TangentSpace 𝓘(ℝ, ℝ) t)) :=
                congrArg _ ((smul_eq_mul x 1).trans (mul_one x)).symm
            _ = x • curveVelocity I σ t := by rw [map_smul, curveVelocity_apply]; rfl
        change (mfderiv I 𝓘(ℝ) φ (σ t)) ((mfderiv 𝓘(ℝ, ℝ) I σ t) _) =
          x • mvfderiv I φ (σ t) (curveVelocity I σ t)
        rw [h1]
        change mvfderiv I φ (σ t) (x • curveVelocity I σ t) =
          x • mvfderiv I φ (σ t) (curveVelocity I σ t)
        rw [map_smul]
      rw [hd.deriv, inner_mgradient]
  have hψ_dd : ∀ t : ℝ,
      HasDerivAt (deriv ψ) (hessian I φ (σ t) (curveVelocity I σ t) (curveVelocity I σ t)) t :=
    fun t ↦ hasDerivAt_deriv_comp_geodesic_at hφ hσ_geo t
  have hψ_dd_eq : ∀ t : ℝ,
      deriv (deriv ψ) t = hessian I φ (σ t) (curveVelocity I σ t) (curveVelocity I σ t) :=
    fun t ↦ (hψ_dd t).deriv
  have hψ_d_cont : Continuous (deriv ψ) := hψ_c2.continuous_deriv (by norm_num)
  have hψ_dd_cont : Continuous (deriv (deriv ψ)) := by
    have h1 : ContDiff ℝ 1 (deriv ψ) :=
      (by simpa only [one_add_one_eq_two] using hψ_c2 : ContDiff ℝ (1 + 1) ψ).deriv'
    exact h1.continuous_deriv le_rfl
  have hφ_ibp : -inner ℝ (mgradient I φ p) (mgradient I g p) =
      -∫ t in (0 : ℝ)..r₀,
        (2 * χ t * deriv χ t * deriv ψ t + χ t ^ 2 * deriv (deriv ψ) t) := by
    have hgrad_ip : -inner ℝ (mgradient I φ p) (mgradient I g p) = deriv ψ 0 := by
      rw [hgrad_eq, inner_neg_right, neg_neg, hb_i₀, hψ_d 0]
      have hcast : ∀ (q : M) (hq : q = p) (w : TangentSpace I q), HEq w u →
          inner ℝ (mgradient I φ p) u = inner ℝ (mgradient I φ q) w := fun q hq w hw ↦ by
        subst hq; rw [eq_of_heq hw]
      exact hcast (σ 0) hσ_0 (curveVelocity I σ 0) (heq_of_eq hσ_vel0)
    let B : ℝ → ℝ := fun t ↦ χ t ^ 2 * deriv ψ t
    have hBd : ∀ t ∈ uIcc 0 r₀,
        HasDerivAt B (2 * χ t * deriv χ t * deriv ψ t + χ t ^ 2 * deriv (deriv ψ) t) t :=
      fun t _ ↦ by
        have hχ2 : HasDerivAt (fun s ↦ χ s ^ 2) (2 * χ t * deriv χ t) t := by
          have hd := ((hχ_sm.differentiable (by simp) t).hasDerivAt.fun_pow 2)
          refine hd.congr_deriv ?_
          simp [mul_comm]
        have h1 := HasDerivAt.fun_mul hχ2 (hψ_dd t)
        refine h1.congr_deriv ?_
        rw [hψ_dd_eq t]
    have hint_B : IntervalIntegrable
        (fun t ↦ 2 * χ t * deriv χ t * deriv ψ t + χ t ^ 2 * deriv (deriv ψ) t) volume 0 r₀ :=
      (((continuous_const.mul hχ_sm.continuous).mul (hχ_sm.continuous_deriv (by simp))).mul
        hψ_d_cont |>.add ((hχ_sm.continuous.pow 2).mul hψ_dd_cont)).intervalIntegrable 0 r₀
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hBd hint_B
    have hB0 : B 0 = deriv ψ 0 := by simp [B, hχ0]
    have hBr₀ : B r₀ = 0 := by simp [B, hχr₀]
    rw [hgrad_ip, hFTC, hBr₀, hB0]
    ring
  have hric_sum : ∀ t : ℝ, ∑ i ∈ rest,
      inner ℝ ((leviCivitaConnection I M).curvatureTensor (σ t) (Eframe i t)
        (curveVelocity I σ t) (curveVelocity I σ t)) (Eframe i t) =
      (leviCivitaConnection I M).ricciTensor (σ t)
        (curveVelocity I σ t) (curveVelocity I σ t) := fun t ↦
    sum_erase_inner_curvatureTensor_eq_ricciTensor (fun i j ↦ hEf_inner i j t)
      (by rw [hcard_uFin, TauCeti.finrank_tangentSpace (I := I) p,
        TauCeti.finrank_tangentSpace (I := I) (σ t)]) (hEf_i₀ t)
  have hint_lap : laplaceBeltrami I g p =
      ∫ t in (0 : ℝ)..r₀, (((Module.finrank ℝ E : ℝ) - 1) * deriv χ t ^ 2 -
        χ t ^ 2 * (leviCivitaConnection I M).ricciTensor (σ t)
          (curveVelocity I σ t) (curveVelocity I σ t)) := by
    have hterm_int : ∀ i ∈ rest, IntervalIntegrable (fun t ↦ deriv χ t ^ 2 - χ t ^ 2 *
        inner ℝ ((leviCivitaConnection I M).curvatureTensor (σ t) (Eframe i t)
          (curveVelocity I σ t) (curveVelocity I σ t)) (Eframe i t)) volume 0 r₀ :=
      fun i _ ↦ by
        have hσ_vel_on : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent (⊤ : ℕ∞)
            (fun t ↦ TotalSpace.mk' E (σ t) (curveVelocity I σ t)) (Icc 0 r₀) := by
          simpa only [← hEf_i₀] using ((hEf_sm i₀).of_le (by simp)).contMDiffOn
        have hEf_on : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent (⊤ : ℕ∞)
            (fun t ↦ TotalSpace.mk' E (σ t) (Eframe i t)) (Icc 0 r₀) :=
          ((hEf_sm i).of_le (by simp)).contMDiffOn
        have hR := contMDiffOn_curvatureTensor_sectionAlong (leviCivitaConnection I M)
          hEf_on hσ_vel_on hσ_vel_on
        have hinn_cont : ContinuousOn (fun t ↦
            inner ℝ ((leviCivitaConnection I M).curvatureTensor (σ t) (Eframe i t)
              (curveVelocity I σ t) (curveVelocity I σ t)) (Eframe i t)) (Icc 0 r₀) :=
          continuousOn_inner_sectionAlong hR.continuousOn (hEf_sm i).continuous.continuousOn
        have hχ2 : ContinuousOn (fun t ↦ χ t ^ 2) (Icc 0 r₀) :=
          (hχ_sm.continuous.pow 2).continuousOn
        have hχ'2 : ContinuousOn (fun t ↦ deriv χ t ^ 2) (Icc 0 r₀) :=
          ((hχ_sm.continuous_deriv (by simp)).pow 2).continuousOn
        exact (hχ'2.sub (hχ2.mul hinn_cont)).intervalIntegrable_of_Icc hr₀_pos.le
    rw [hlap_eq, ← intervalIntegral.integral_finsetSum hterm_int]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have hcard_rest : (rest.card : ℝ) = (Module.finrank ℝ E : ℝ) - 1 := by
      have hc : rest.card + 1 = Module.finrank ℝ E := by
        simpa only [rest, Finset.card_univ, hcard_uFin,
          TauCeti.finrank_tangentSpace (I := I) p] using
          Finset.card_erase_add_one (Finset.mem_univ i₀)
      have hc_r : (rest.card : ℝ) + 1 = (Module.finrank ℝ E : ℝ) := by exact_mod_cast hc
      linarith
    rw [hcard_rest, hric_sum t]
  have hric_cont : Continuous (fun t ↦ (leviCivitaConnection I M).ricciTensor (σ t)
      (curveVelocity I σ t) (curveVelocity I σ t)) := by
    simp_rw [← hric_sum]
    have hterm_cont : ∀ i : uFin, Continuous (fun t ↦
        inner ℝ ((leviCivitaConnection I M).curvatureTensor (σ t) (Eframe i t)
          (curveVelocity I σ t) (curveVelocity I σ t)) (Eframe i t)) := fun i ↦ by
      have hσ_vel_on : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent (⊤ : ℕ∞)
          (fun t ↦ TotalSpace.mk' E (σ t) (curveVelocity I σ t)) univ := by
        simpa only [← hEf_i₀] using ((hEf_sm i₀).of_le (by simp)).contMDiffOn
      have hEf_on : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent (⊤ : ℕ∞)
          (fun t ↦ TotalSpace.mk' E (σ t) (Eframe i t)) univ :=
        ((hEf_sm i).of_le (by simp)).contMDiffOn
      have hR := contMDiffOn_curvatureTensor_sectionAlong (leviCivitaConnection I M)
        hEf_on hσ_vel_on hσ_vel_on
      exact continuousOn_univ.mp
        (continuousOn_inner_sectionAlong hR.continuousOn (hEf_sm i).continuous.continuousOn)
    have hsum_cont : ∀ s : Finset uFin, Continuous (fun t ↦
        ∑ i ∈ s, inner ℝ ((leviCivitaConnection I M).curvatureTensor (σ t) (Eframe i t)
          (curveVelocity I σ t) (curveVelocity I σ t)) (Eframe i t)) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp [continuous_const]
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hterm_cont a).add ih
    exact hsum_cont rest
  have hint1 : IntervalIntegrable (fun t ↦ ((Module.finrank ℝ E : ℝ) - 1) * deriv χ t ^ 2 -
      χ t ^ 2 * (leviCivitaConnection I M).ricciTensor (σ t)
        (curveVelocity I σ t) (curveVelocity I σ t)) volume 0 r₀ :=
    ((continuous_const.mul ((hχ_sm.continuous_deriv (by simp)).pow 2)).sub
      ((hχ_sm.continuous.pow 2).mul hric_cont)).intervalIntegrable 0 r₀
  have hint2 : IntervalIntegrable
      (fun t ↦ 2 * χ t * deriv χ t * deriv ψ t + χ t ^ 2 * deriv (deriv ψ) t) volume 0 r₀ :=
    (((continuous_const.mul hχ_sm.continuous).mul (hχ_sm.continuous_deriv (by simp))).mul
      hψ_d_cont |>.add ((hχ_sm.continuous.pow 2).mul hψ_dd_cont)).intervalIntegrable 0 r₀
  have hint2_neg : IntervalIntegrable
      (fun t ↦ -(2 * χ t * deriv χ t * deriv ψ t + χ t ^ 2 * deriv (deriv ψ) t)) volume 0 r₀ :=
    hint2.neg
  have hint_rhs : IntervalIntegrable
      (fun t ↦ (m - 1) * deriv χ t ^ 2 + K * χ t ^ 2) volume 0 r₀ :=
    ((continuous_const.mul ((hχ_sm.continuous_deriv (by simp)).pow 2)).add
      (continuous_const.mul (hχ_sm.continuous.pow 2))).intervalIntegrable 0 r₀
  rw [weightedLaplacian_def, hint_lap, sub_eq_add_neg, hφ_ibp, ← intervalIntegral.integral_neg,
    ← intervalIntegral.integral_add hint1 hint2_neg]
  refine (intervalIntegral.integral_mono_on hr₀_pos.le (hint1.add hint2_neg) hint_rhs
    fun t ht ↦ ?_).trans_eq hχ_int
  have hric_t := hRic t ht (curveVelocity I σ t)
  rw [hσ_speed t, one_pow, mul_one, bakryEmeryRicciDim_apply, bakryEmeryRicci_apply,
    ← inner_mgradient, ← hψ_d t, ← hψ_dd_eq t] at hric_t
  rcases hm.eq_or_lt with hmn_eq | hmn_lt
  · have hgrad0 : ∀ x, mgradient I φ x = 0 := hm_eq hmn_eq
    have hψ'_0 : deriv ψ t = 0 := by rw [hψ_d t, hgrad0, inner_zero_left]
    have hψ''_0 : deriv (deriv ψ) t = 0 := by
      have heq : deriv ψ = fun _ ↦ 0 := funext fun s ↦ by rw [hψ_d s, hgrad0, inner_zero_left]
      rw [heq, deriv_const]
    have hmn_bound : ∀ (nR dχ χt ricV : ℝ),
        -K ≤ ricV + 0 - (nR - nR)⁻¹ * (0 * 0) →
        (nR - 1) * dχ ^ 2 - χt ^ 2 * ricV + -(2 * χt * dχ * 0 + χt ^ 2 * 0) ≤
          (nR - 1) * dχ ^ 2 + K * χt ^ 2 := by
      intro nR dχ χt ricV hr
      simp only [sub_self, inv_zero, sub_zero, add_zero, mul_zero] at hr ⊢
      nlinarith [sq_nonneg χt]
    rw [hmn_eq, hψ'_0, hψ''_0] at hric_t
    rw [← hmn_eq] at hric_t
    rw [← hmn_eq, hψ'_0, hψ''_0]
    exact hmn_bound (Module.finrank ℝ E : ℝ) (deriv χ t) (χ t) _ hric_t
  · have hpt_bound : ∀ (nR m' K' dχ χt ψ' ψ'' ricV : ℝ), nR < m' →
        -K' ≤ ricV + ψ'' - (m' - nR)⁻¹ * (ψ' * ψ') →
        (nR - 1) * dχ ^ 2 - χt ^ 2 * ricV + -(2 * χt * dχ * ψ' + χt ^ 2 * ψ'') ≤
          (m' - 1) * dχ ^ 2 + K' * χt ^ 2 := by
      intro nR m' K' dχ χt ψ' ψ'' ricV hm_lt' hric
      have hm_pos : 0 < m' - nR := sub_pos.mpr hm_lt'
      have hsq_compl : (nR - 1) * dχ ^ 2 - 2 * χt * dχ * ψ' -
          (m' - nR)⁻¹ * (χt ^ 2 * ψ' ^ 2) =
          (m' - 1) * dχ ^ 2 - (m' - nR)⁻¹ * ((m' - nR) * dχ + χt * ψ') ^ 2 := by
        field_simp [hm_pos.ne']
        ring
      have hsq_nn : 0 ≤ (m' - nR)⁻¹ * ((m' - nR) * dχ + χt * ψ') ^ 2 :=
        mul_nonneg (inv_nonneg.mpr hm_pos.le) (sq_nonneg _)
      have hric_mul : χt ^ 2 * (-K' + (m' - nR)⁻¹ * ψ' ^ 2) ≤ χt ^ 2 * (ricV + ψ'') :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg χt)
      linarith
    exact hpt_bound (Module.finrank ℝ E : ℝ) m K (deriv χ t) (χ t) (deriv ψ t)
      (deriv (deriv ψ) t)
      ((leviCivitaConnection I M).ricciTensor (σ t) (curveVelocity I σ t)
        (curveVelocity I σ t))
      hmn_lt hric_t

/-- **Calabi smooth distance barrier under a local `m`-Bakry–Émery Ricci lower bound.**
Variant of `exists_smooth_upperBarrier_dist_of_bakryEmeryRicciDim_ge` requiring
`Ric_φ^{m - n} ≥ -K g` only on `Metric.closedBall x₀ (dist x₀ p)`. -/
theorem exists_smooth_upperBarrier_dist_of_bakryEmeryRicciDim_ge_on_closedBall [CompleteSpace M]
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 2 φ)
    {m K : ℝ} (hm : (Module.finrank ℝ E : ℝ) ≤ m)
    (hm_eq : (Module.finrank ℝ E : ℝ) = m → ∀ x : M, mgradient I φ x = 0)
    (hK : 0 ≤ K)
    {x₀ p : M} (hp : p ≠ x₀)
    (hRic : ∀ x ∈ Metric.closedBall x₀ (dist x₀ p), ∀ (v : TangentSpace I x),
      -K * ‖v‖ ^ 2 ≤ bakryEmeryRicciDim I φ (m - (Module.finrank ℝ E : ℝ)) x v v) :
    ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) ∞ g p ∧ g p = dist x₀ p ∧
      (∀ᶠ x in 𝓝 p, dist x₀ x ≤ g x) ∧
      ‖mgradient I g p‖ = 1 ∧
      weightedLaplacian I φ g p ≤
        (if m = 1 then 0 else (m - 1) * modelCotangent (-K / (m - 1)) (dist x₀ p)) := by
  classical
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have hcomp_all : ∀ x : M, expDomain I M x = univ :=
    fun x ↦ expDomain_eq_univ_of_completeSpace x
  set r₀ : ℝ := dist x₀ p
  have hr₀_pos : 0 < r₀ := dist_pos.mpr hp.symm
  obtain ⟨w, hw_exp, hw_norm⟩ := exists_riemannianExp_eq_and_norm_eq_dist (hcomp_all p) x₀
  have hw_r₀ : ‖w‖ = r₀ := by simpa only [dist_comm] using hw_norm
  have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_r₀; linarith
  have hdim_pos : 1 ≤ Module.finrank ℝ E := by
    have hpt : 0 < Module.finrank ℝ (TangentSpace I p) :=
      Module.finrank_pos_iff.mpr ⟨⟨w, 0, hw_ne⟩⟩
    rwa [TauCeti.finrank_tangentSpace (I := I) p] at hpt
  have hm1 : 1 ≤ m := le_trans (by exact_mod_cast hdim_pos) hm
  let u : TangentSpace I p := r₀⁻¹ • w
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr₀_pos), hw_r₀,
      inv_mul_cancel₀ hr₀_pos.ne']
  let σ : ℝ → M := fun t ↦ riemannianExp I M p (t • u)
  have hJ : geodesicInterval I M p u = univ := by
    rw [geodesicInterval_eq_preimage_expDomain, hcomp_all p, preimage_univ]
  have hσ_eq : σ = maximalGeodesic I M p u := funext fun t ↦ riemannianExp_smul p u t
  have hσ_geo : IsGeodesicCurve I σ := by
    rw [hσ_eq, ← isGeodesicCurveOn_univ, ← hJ]
    exact (isGeodesicCurveOnFrom_maximalGeodesic p u).isGeodesicCurveOn
  have hσ_smooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ σ := hσ_geo.contMDiff_infty
  have hσ_0 : σ 0 = p := by simp [σ]
  have hσ_r₀ : σ r₀ = x₀ := by
    dsimp only [σ, u]
    rw [smul_smul, mul_inv_cancel₀ hr₀_pos.ne', one_smul, hw_exp]
  have hσ_vel0 : curveVelocity I σ 0 = u := by
    have hvel := (isGeodesicCurveOnFrom_maximalGeodesic p u).velocity_heq
    rw [hJ, curveVelocityWithin_univ, ← hσ_eq] at hvel
    exact eq_of_heq hvel
  have hσ_speed : ∀ t : ℝ, ‖curveVelocity I σ t‖ = 1 := fun t ↦ by
    rw [hσ_eq, ← curveVelocityWithin_univ, ← hJ, norm_curveVelocityWithin_maximalGeodesic
      (hJ ▸ mem_univ t), hu_norm]
  obtain ⟨uFin, b, i₀, hb_i₀⟩ := exists_orthonormalBasis_extending_unit u hu_norm
  have hcard_uFin : Fintype.card uFin = Module.finrank ℝ (TangentSpace I p) :=
    (Module.finrank_eq_card_basis b.toBasis).symm
  obtain ⟨Eframe, hEf0, hEf_sm, hEf_par, hEf_inner⟩ :=
    exists_parallelOrthonormalFrame_of_basis hσ_geo hσ_0 b
  have hEf_i₀ : ∀ t : ℝ, Eframe i₀ t = curveVelocity I σ t := fun t ↦ by
    have hacc : ∀ s : ℝ, alongCurve (leviCivitaConnection I M) σ (curveVelocity I σ) s = 0 :=
      fun s ↦ by rw [← acceleration_def]; exact (isGeodesicCurve_iff.mp hσ_geo).2 s
    have hcast : ∀ (q : M) (hq : q = p) (w : TangentSpace I p),
        HEq (hq.symm ▸ w : TangentSpace I q) w := fun q hq w ↦ by subst hq; rfl
    exact ((isMetricCompatible_leviCivitaConnection I).eq_of_alongCurveWithin_eq_zero
      (s := univ) isPreconnected_univ
      (fun s _ ↦ ((hσ_smooth s).mdifferentiableAt (by simp)).mdifferentiableWithinAt)
      (fun s _ ↦ (differentiableAt_sectionCoord σ (Eframe i₀)
        ((hEf_sm i₀ s).mdifferentiableAt (by simp))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)).differentiableWithinAt)
      (fun s _ ↦ (differentiableAt_sectionCoord_curveVelocity (I := I) (E := E) (γ := σ)
        (hσ_smooth.of_le (by simp)).contMDiffOn isOpen_univ (mem_univ s)).differentiableWithinAt)
      (fun s _ ↦ by rw [alongCurveWithin_univ]; exact hEf_par i₀ s)
      (fun s _ ↦ by rw [alongCurveWithin_univ]; exact hacc s)
      (mem_univ (0 : ℝ)) (mem_univ t)
      (by
        rw [hEf0 i₀, hb_i₀, hσ_vel0]
        exact eq_of_heq (hcast (σ 0) hσ_0 u)))
  obtain ⟨χ, hχ_sm, hχ0, hχr₀, hχ_int⟩ := exists_barrierProfile hm1 hK hr₀_pos
  set rest : Finset uFin := Finset.univ.erase i₀
  let P0 : TangentSpace I p → ∀ t, TangentSpace I (σ t) :=
    fun v t ↦ inner ℝ (b i₀) v • curveVelocity I σ t
  let Porth : TangentSpace I p → ∀ t, TangentSpace I (σ t) :=
    fun v t ↦ ∑ j ∈ rest, inner ℝ (b j) v • Eframe j t
  let V : TangentSpace I p → ∀ t, TangentSpace I (σ t) :=
    fun v t ↦ (1 - t / r₀) • P0 v t + χ t • Porth v t
  let F : TangentSpace I p × ℝ → M := fun z ↦ riemannianExp I M (σ z.2) (V z.1 z.2)
  have hP0_0 : ∀ v, P0 v 0 = (hσ_0.symm ▸ (inner ℝ (b i₀) v • b i₀) : TangentSpace I (σ 0)) :=
    fun v ↦ by
      dsimp only [P0]
      rw [← hEf_i₀ 0, hEf0 i₀]
      have hcast : ∀ (q : M) (hq : q = p) (c : ℝ) (w : TangentSpace I p),
          c • (hq.symm ▸ w : TangentSpace I q) = (hq.symm ▸ (c • w) : TangentSpace I q) := by
        intro q hq c w; subst hq; rfl
      exact hcast (σ 0) hσ_0 _ _
  have hV0 : ∀ v, V v 0 = (hσ_0.symm ▸ v : TangentSpace I (σ 0)) := fun v ↦ by
    dsimp only [V]
    rw [zero_div, sub_zero, one_smul, hχ0, one_smul]
    have hcast : ∀ (q : M) (hq : q = p) (w : TangentSpace I p),
        (inner ℝ (b i₀) w • (hq.symm ▸ b i₀ : TangentSpace I q) +
          ∑ j ∈ rest, inner ℝ (b j) w • (hq.symm ▸ b j : TangentSpace I q)) =
          (hq.symm ▸ w : TangentSpace I q) := by
      intro q hq w; subst hq
      rw [Finset.add_sum_erase Finset.univ (fun j ↦ inner ℝ (b j) w • b j) (Finset.mem_univ i₀)]
      exact b.sum_repr' w
    dsimp only [P0, Porth]
    simp_rw [← hEf_i₀ 0, hEf0]
    exact hcast (σ 0) hσ_0 v
  have hVr₀ : ∀ v, V v r₀ = 0 := fun v ↦ by
    dsimp only [V]
    rw [div_self hr₀_pos.ne', sub_self, zero_smul, hχr₀, zero_smul, add_zero]
  have hV_sm : ContMDiff (𝓘(ℝ, TangentSpace I p × ℝ)) I.tangent ∞
      (fun z : TangentSpace I p × ℝ ↦ TotalSpace.mk' E (σ z.2) (V z.1 z.2)) := by
    have hlin_sm : ContMDiff (𝓘(ℝ, TangentSpace I p × ℝ)) 𝓘(ℝ) ∞
        (fun z : TangentSpace I p × ℝ ↦ 1 - z.2 / r₀) :=
      contMDiff_iff_contDiff.mpr (contDiff_const.sub (contDiff_snd.div_const r₀))
    have hχ_comp : ContMDiff (𝓘(ℝ, TangentSpace I p × ℝ)) 𝓘(ℝ) ∞
        (fun z : TangentSpace I p × ℝ ↦ χ z.2) :=
      (hχ_sm.comp contDiff_snd).contMDiff
    have hP0_sm : ContMDiff (𝓘(ℝ, TangentSpace I p × ℝ)) I.tangent ∞
        (fun z : TangentSpace I p × ℝ ↦ TotalSpace.mk' E (σ z.2) (P0 z.1 z.2)) := by
      have hc : ContMDiff (𝓘(ℝ, TangentSpace I p × ℝ)) 𝓘(ℝ) ∞
          (fun z : TangentSpace I p × ℝ ↦ inner ℝ (b i₀) z.1) :=
        contMDiff_iff_contDiff.mpr (contDiff_const.inner ℝ contDiff_fst)
      have hEf0_sm : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
          (fun t ↦ TotalSpace.mk' E (σ t) (curveVelocity I σ t)) := by
        simpa only [← hEf_i₀] using hEf_sm i₀
      exact hc.smul_totalSpace (hEf0_sm.comp contDiff_snd.contMDiff)
    have hPorth_sm : ContMDiff (𝓘(ℝ, TangentSpace I p × ℝ)) I.tangent ∞
        (fun z : TangentSpace I p × ℝ ↦ TotalSpace.mk' E (σ z.2) (Porth z.1 z.2)) := by
      refine ContMDiff.sum_sectionAlong rest
        (fun j (z : TangentSpace I p × ℝ) ↦ inner ℝ (b j) z.1 • Eframe j z.2)
        (hσ_smooth.comp contDiff_snd.contMDiff) fun j _ ↦ ?_
      have hc : ContMDiff (𝓘(ℝ, TangentSpace I p × ℝ)) 𝓘(ℝ) ∞
          (fun z : TangentSpace I p × ℝ ↦ inner ℝ (b j) z.1) :=
        contMDiff_iff_contDiff.mpr (contDiff_const.inner ℝ contDiff_fst)
      exact hc.smul_totalSpace ((hEf_sm j).comp contDiff_snd.contMDiff)
    exact (hlin_sm.smul_totalSpace hP0_sm).add_sectionAlong (hχ_comp.smul_totalSpace hPorth_sm)
  have hF_sm : ContMDiff (𝓘(ℝ, TangentSpace I p × ℝ)) I ∞ F := by
    have hexp_all : ContMDiff I.tangent I ∞
        (fun z : TangentBundle I M ↦ riemannianExp I M z.proj z.snd) := by
      have huniv : {z : TangentBundle I M | z.snd ∈ expDomain I M z.proj} = univ := by
        ext z
        simp only [mem_ofPred_eq, mem_univ, iff_true]
        exact hcomp_all z.proj ▸ mem_univ z.snd
      simpa only [huniv, contMDiffOn_univ] using
        contMDiffOn_riemannianExp_tangentBundle (I := I) (M := M)
    exact hexp_all.comp hV_sm
  let G : TangentSpace I p × ℝ → ℝ := fun z ↦
    inner ℝ (mfderiv 𝓘(ℝ, TangentSpace I p × ℝ) I F z (0, (1 : ℝ)))
      (mfderiv 𝓘(ℝ, TangentSpace I p × ℝ) I F z (0, (1 : ℝ)))
  have hG_sm : ContDiff ℝ ∞ G := by
    simpa only [contDiffOn_univ] using
      hF_sm.contMDiffOn.contDiffOn_inner_mfderiv (m := (∞ : ℕ∞ω)) (by simp) isOpen_univ
        ((0 : TangentSpace I p), (1 : ℝ)) ((0 : TangentSpace I p), (1 : ℝ))
  have hG_eq : ∀ (v : TangentSpace I p) (t : ℝ),
      G (v, t) = ‖curveVelocity I (fun s ↦ F (v, s)) t‖ ^ 2 := fun v t ↦ by
    rw [← real_inner_self_eq_norm_sq]
    have hvel : curveVelocity I (fun s ↦ F (v, s)) t =
        mfderiv 𝓘(ℝ, TangentSpace I p × ℝ) I F (v, t) (0, 1) := by
      have hmd : MDifferentiableAt 𝓘(ℝ, TangentSpace I p × ℝ) I F (v, t) :=
        (hF_sm (v, t)).mdifferentiableAt (by simp)
      have hpath_f : HasFDerivAt (𝕜 := ℝ) (fun s : ℝ ↦ (v, s))
          ((0 : ℝ →L[ℝ] TangentSpace I p).prod (ContinuousLinearMap.id ℝ ℝ)) t :=
        (hasFDerivAt_const (𝕜 := ℝ) v t).prodMk (hasFDerivAt_id (𝕜 := ℝ) t)
      have hpath := hasMFDerivAt_iff_hasFDerivAt.mpr hpath_f
      have hcomp := (hmd.hasMFDerivAt.comp t hpath).mfderiv
      rw [curveVelocity_apply]
      have hev := congrFun (congrArg DFunLike.coe hcomp) (1 : ℝ)
      exact hev.trans rfl
    rw [hvel]
  let Efun : TangentSpace I p → ℝ := fun v ↦ energy I (fun t ↦ F (v, t)) 0 r₀
  have hEfun_sm : ContDiff ℝ ∞ Efun := by
    have hint : ContDiff ℝ ∞ (fun v ↦ (∫ t in (0 : ℝ)..r₀, G (v, t)) / 2) :=
      (contDiff_intervalIntegral_univ hG_sm hr₀_pos.le).div_const 2
    have hint' : ContDiffOn ℝ ∞ Efun univ :=
      hint.contDiffOn.congr fun v _ ↦ by
        dsimp only [Efun]
        rw [energy_def]
        congr 1
        exact intervalIntegral.integral_congr fun t _ ↦ (hG_eq v t).symm
    exact contDiffOn_univ.mp hint'
  have hF_zero : (fun t ↦ F (0, t)) = σ := funext fun t ↦ by
    dsimp only [F, V, P0, Porth]
    simp [riemannianExp_zero]
  have hEfun_zero : Efun 0 = r₀ / 2 := by
    dsimp only [Efun]
    rw [hF_zero, energy_def]
    have hint : ∫ t in (0 : ℝ)..r₀, ‖curveVelocity I σ t‖ ^ 2 = r₀ := by
      simp_rw [hσ_speed, one_pow, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    rw [hint]
  obtain ⟨R, hR_pos, hU⟩ := exists_isNormalDomain_ball (I := I) (M := M) p
  let U : Set (TangentSpace I p) := ball 0 R
  let Qfun : TangentSpace I p → ℝ := fun v ↦ Real.sqrt (2 * r₀ * Efun v)
  have hQ0_arg : 2 * r₀ * Efun 0 = r₀ ^ 2 := by rw [hEfun_zero]; ring
  have hQ0 : Qfun 0 = r₀ := by
    dsimp only [Qfun]
    rw [hQ0_arg, Real.sqrt_sq hr₀_pos.le]
  have hQ_sm : ContDiffAt ℝ ∞ Qfun 0 :=
    ((contDiff_const.mul hEfun_sm).contDiffAt).sqrt (by rw [hQ0_arg]; positivity)
  let g : M → ℝ := fun x ↦ Qfun (riemannianLog I M p U x)
  have hp_img : p ∈ riemannianExp I M p '' U :=
    ⟨0, mem_ball_self hR_pos, riemannianExp_zero p⟩
  have hlog_sm : ContMDiffAt I 𝓘(ℝ, TangentSpace I p) ∞ (riemannianLog I M p U) p :=
    hU.contMDiffOn_riemannianLog.contMDiffAt (hU.isOpen_image.mem_nhds hp_img)
  have hQ_md : ContMDiffAt 𝓘(ℝ, TangentSpace I p) 𝓘(ℝ) ∞ Qfun (riemannianLog I M p U p) := by
    rw [hU.riemannianLog_self]
    exact hQ_sm.contMDiffAt
  have hg_sm : ContMDiffAt I 𝓘(ℝ) ∞ g p := hQ_md.comp p hlog_sm
  have hg_p : g p = r₀ := by dsimp only [g]; rw [hU.riemannianLog_self, hQ0]
  have hg_ge : ∀ᶠ x in 𝓝 p, dist x₀ x ≤ g x := by
    filter_upwards [hU.isOpen_image.mem_nhds hp_img] with x hx
    set v := riemannianLog I M p U x
    have hv_exp : riemannianExp I M p v = x := riemannianExp_riemannianLog hx
    have hcv_0 : F (v, 0) = x := by
      dsimp only [F]
      rw [hV0 v]
      have hcast : ∀ (q : M) (hq : q = p) (w : TangentSpace I p),
          riemannianExp I M q (hq.symm ▸ w : TangentSpace I q) = riemannianExp I M p w := by
        intro q hq w; subst hq; rfl
      rw [hcast (σ 0) hσ_0 v, hv_exp]
    have hcv_r₀ : F (v, r₀) = x₀ := by dsimp only [F]; rw [hVr₀ v, riemannianExp_zero, hσ_r₀]
    have hcv_c1 : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (fun t ↦ F (v, t)) (Icc 0 r₀) :=
      ((hF_sm.comp (contDiff_const.prodMk contDiff_id).contMDiff).of_le (by simp)).contMDiffOn
    have hG_int : IntervalIntegrable
        (fun t : ℝ ↦ ‖curveVelocity I (fun s ↦ F (v, s)) t‖ ^ 2) volume 0 r₀ :=
      ((hG_sm.continuous.comp (continuous_const.prodMk continuous_id)).congr fun t ↦
        hG_eq v t).intervalIntegrable 0 r₀
    have hed : edist x₀ x ≤ ENNReal.ofReal (Qfun v) := by
      rw [edist_comm]
      calc edist x x₀
          = edist (F (v, 0)) (F (v, r₀)) := by rw [hcv_0, hcv_r₀]
        _ ≤ pathELength I (fun t ↦ F (v, t)) 0 r₀ :=
            IsRiemannianManifold.edist_le_pathELength hcv_c1 hr₀_pos.le
        _ ≤ ENNReal.ofReal √(2 * (r₀ - 0) * energy I (fun t ↦ F (v, t)) 0 r₀) :=
            pathELength_le_ofReal_sqrt_energy_of_intervalIntegrable hr₀_pos.le hG_int
        _ = ENNReal.ofReal (Qfun v) := by simp [Qfun, Efun]
    rw [edist_dist] at hed
    exact (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).mp hed
  have htangent_calc : ∀ i : uFin,
      let η : ℝ → M := fun s ↦ riemannianExp I M p (s • b i)
      IsGeodesicCurve I η ∧ η 0 = p ∧
      ((by simp [η] : η 0 = p) ▸ curveVelocity I η 0 : TangentSpace I p) = b i ∧
      HasDerivAt (g ∘ η) (if i = i₀ then -1 else 0) 0 ∧
      (i = i₀ → hessian I g p (b i) (b i) = 0) ∧
      (i ∈ rest → hessian I g p (b i) (b i) =
        ∫ t in (0 : ℝ)..r₀, (deriv χ t ^ 2 - χ t ^ 2 *
          inner ℝ ((leviCivitaConnection I M).curvatureTensor (σ t) (Eframe i t)
            (curveVelocity I σ t) (curveVelocity I σ t)) (Eframe i t))) := by
    intro i
    let η : ℝ → M := fun s ↦ riemannianExp I M p (s • b i)
    have hJη : geodesicInterval I M p (b i) = univ := by
      rw [geodesicInterval_eq_preimage_expDomain, hcomp_all p, preimage_univ]
    have hη_eq : η = maximalGeodesic I M p (b i) := funext fun s ↦ riemannianExp_smul p (b i) s
    have hη_geo : IsGeodesicCurve I η := by
      rw [hη_eq, ← isGeodesicCurveOn_univ, ← hJη]
      exact (isGeodesicCurveOnFrom_maximalGeodesic p (b i)).isGeodesicCurveOn
    have hη0 : η 0 = p := by simp [η]
    have hη_vel0 : (hη0 ▸ curveVelocity I η 0 : TangentSpace I p) = b i := by
      have hvel := (isGeodesicCurveOnFrom_maximalGeodesic p (b i)).velocity_heq
      rw [hJη, curveVelocityWithin_univ, ← hη_eq] at hvel
      have hcast : ∀ (q : M) (hq : q = p) (v' : TangentSpace I q),
          HEq (hq ▸ v' : TangentSpace I p) v' := by intro q hq v'; subst hq; rfl
      exact eq_of_heq ((hcast (η 0) hη0 (curveVelocity I η 0)).trans hvel)
    have hgη_ev : g ∘ η =ᶠ[𝓝 (0 : ℝ)] fun s ↦ Qfun (s • b i) := by
      have hball_nhds : ∀ᶠ s in 𝓝 (0 : ℝ), s • b i ∈ U :=
        ((continuous_id.smul continuous_const).continuousAt (x := (0 : ℝ))).preimage_mem_nhds
          (by simpa [U] using isOpen_ball.mem_nhds (mem_ball_self hR_pos))
      filter_upwards [hball_nhds] with s hs
      dsimp only [Function.comp_apply, g, η]
      rw [hU.riemannianLog_riemannianExp hs]
    have h1 := hasDerivAt_deriv_comp_geodesic_eq_hessian (hg_sm.of_le (by simp)) hη_geo hη0
    rw [hη_vel0] at h1
    by_cases hi : i = i₀
    · have hF_i : ∀ s t, F (s • b i, t) = σ (s + (1 - s / r₀) * t) := fun s t ↦ by
        have hP0_s : P0 (s • b i) t = s • curveVelocity I σ t := by
          dsimp only [P0]
          rw [← hi, real_inner_smul_right, b.inner_eq_one, mul_one]
        have hPorth_s : Porth (s • b i) t = 0 := by
          dsimp only [Porth]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hne : j ≠ i := fun h ↦ Finset.ne_of_mem_erase hj (h.trans hi)
          rw [real_inner_smul_right, orthonormal_iff_ite.mp b.orthonormal j i]
          simp only [hne, ↓reduceIte, mul_zero, zero_smul]
        have hV_s : V (s • b i) t = ((1 - t / r₀) * s) • curveVelocity I σ t := by
          dsimp only [V]
          rw [hP0_s, hPorth_s, smul_zero, add_zero, smul_smul]
        dsimp only [F]
        rw [hV_s]
        have hadd : σ (t + (1 - t / r₀) * s) = riemannianExp I M (σ t)
            (((1 - t / r₀) * s) • curveVelocity I σ t) := by
          have hmadd := maximalGeodesic_add (I := I) (M := M) (p := p) (v := u)
            (t := t) (s := (1 - t / r₀) * s) (hJ ▸ mem_univ t) (hJ ▸ mem_univ _)
          rw [← hσ_eq, hJ, curveVelocityWithin_univ] at hmadd
          rw [hmadd, ← riemannianExp_smul]
        rw [← hadd]
        congr 1
        field_simp [hr₀_pos.ne']
        ring
      have hQ_s : ∀ᶠ s in 𝓝 (0 : ℝ), Qfun (s • b i) = r₀ - s := by
        filter_upwards [Ioo_mem_nhds (by linarith : -r₀ < 0) hr₀_pos] with s hs
        have hE : Efun (s • b i) = r₀ / 2 * (1 - s / r₀) ^ 2 := by
          dsimp only [Efun]
          have hcongr_e : energy I (fun q ↦ F (s • b i, q)) 0 r₀ =
              energy I (fun q ↦ σ (s + (1 - s / r₀) * q)) 0 r₀ :=
            energy_congr fun q _ ↦ hF_i s q
          rw [hcongr_e, energy_def]
          have hvel_s : ∀ t : ℝ,
              ‖curveVelocity I (fun q ↦ σ (s + (1 - s / r₀) * q)) t‖ ^ 2 = (1 - s / r₀) ^ 2 :=
            fun t ↦ by
              rw [curveVelocity_comp_affine hσ_smooth s (1 - s / r₀) t, norm_smul,
                Real.norm_eq_abs, hσ_speed, mul_one, sq_abs]
          simp_rw [hvel_s, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
          ring
        dsimp only [Qfun]
        rw [hE]
        have hsq : 2 * r₀ * (r₀ / 2 * (1 - s / r₀) ^ 2) = (r₀ - s) ^ 2 := by
          field_simp [hr₀_pos.ne']
        rw [hsq, Real.sqrt_sq (by linarith [hs.2])]
      have hgη_lin : g ∘ η =ᶠ[𝓝 (0 : ℝ)] fun s ↦ r₀ - s := hgη_ev.trans hQ_s
      have hd1 : HasDerivAt (g ∘ η) (-1) 0 := by
        have hlin : HasDerivAt (fun s : ℝ ↦ r₀ - s) (-1) 0 := by
          simpa using (hasDerivAt_const (0 : ℝ) r₀).fun_sub (hasDerivAt_id' 0)
        exact hlin.congr_of_eventuallyEq hgη_lin
      have hd2 : HasDerivAt (deriv (g ∘ η)) 0 0 := by
        have hder_ev : deriv (g ∘ η) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (-1 : ℝ) := by
          filter_upwards [hgη_lin.eventuallyEq_nhds] with s hs
          rw [hs.deriv_eq, ((hasDerivAt_const s r₀).fun_sub (hasDerivAt_id' s)).deriv]
          norm_num
        exact (hasDerivAt_const (0 : ℝ) (-1 : ℝ)).congr_of_eventuallyEq hder_ev
      exact ⟨hη_geo, hη0, hη_vel0, by split_ifs; exact hd1,
        fun _ ↦ h1.unique hd2, fun hi' ↦ absurd hi (Finset.ne_of_mem_erase hi')⟩
    · have hi_rest : i ∈ rest := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
      let Vi : ∀ t, TangentSpace I (σ t) := fun t ↦ χ t • Eframe i t
      have hP0_s : ∀ s t, P0 (s • b i) t = 0 := fun s t ↦ by
        dsimp only [P0]
        rw [real_inner_smul_right, orthonormal_iff_ite.mp b.orthonormal i₀ i]
        simp only [Ne.symm hi, ↓reduceIte, mul_zero, zero_smul]
      have hPorth_s : ∀ s t, Porth (s • b i) t = s • Eframe i t := fun s t ↦ by
        dsimp only [Porth]
        rw [Finset.sum_eq_single i]
        · rw [real_inner_smul_right, b.inner_eq_one, mul_one]
        · intro j _ hji
          rw [real_inner_smul_right, orthonormal_iff_ite.mp b.orthonormal j i]
          simp only [hji, ↓reduceIte, mul_zero, zero_smul]
        · intro hni; exact absurd hi_rest hni
      have hVi_eq : ∀ s t, F (s • b i, t) = exponentialVariation I σ Vi s t := fun s t ↦ by
        dsimp only [F, V, Vi]
        rw [hP0_s s t, smul_zero, zero_add, hPorth_s s t, smul_comm, exponentialVariation_apply]
      have hVi_sm : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
          (fun t ↦ TotalSpace.mk' E (σ t) (Vi t)) :=
        hχ_sm.contMDiff.smul_totalSpace (hEf_sm i)
      let Ei : ℝ → ℝ := fun s ↦ Efun (s • b i)
      have hEi_sm : ContDiff ℝ ∞ Ei := hEfun_sm.comp (contDiff_id.smul contDiff_const)
      have hEi_eq : Ei = fun s ↦ energy I (exponentialVariation I σ Vi s) 0 r₀ :=
        funext fun s ↦ energy_congr fun t _ ↦ hVi_eq s t
      have hEi0 : Ei 0 = r₀ / 2 := by simpa only [Ei, zero_smul] using hEfun_zero
      have hEi_d0 : HasDerivAt Ei 0 0 := by
        rw [hEi_eq]
        have hfv := hasDerivAt_energy (I := I) (M := M) (F := exponentialVariation I σ Vi)
          (a := 0) (b := r₀) fun t _ ↦
            (contMDiffAt_exponentialVariation_zero σ Vi (n := (2 : ℕ∞))
              ((hVi_sm t).of_le (by simp))).of_le (by simp)
        refine hfv.congr_deriv ?_
        have hzero : exponentialVariation I σ Vi 0 = σ := exponentialVariation_zero σ Vi
        have hgen_vel : ∀ (t : ℝ) (γ : ℝ → M), γ = σ →
            (v₁ : TangentSpace I (γ t)) → HEq v₁ (Vi t) →
            inner ℝ v₁ (curveVelocity I γ t) = inner ℝ (Vi t) (curveVelocity I σ t) := by
          rintro t γ rfl v₁ h1; rw [eq_of_heq h1]
        have hgen_acc : ∀ (t : ℝ) (γ : ℝ → M), γ = σ →
            (v₁ : TangentSpace I (γ t)) →
            (leviCivitaConnection I M).acceleration σ t = 0 →
            inner ℝ v₁ ((leviCivitaConnection I M).acceleration γ t) = 0 := by
          rintro t γ rfl v₁ h0; rw [h0, inner_zero_right]
        have hVr : inner ℝ (variationField I (exponentialVariation I σ Vi) r₀)
            (curveVelocity I (exponentialVariation I σ Vi 0) r₀) = 0 := by
          rw [hgen_vel r₀ _ hzero _ (heq_of_eq (variationField_exponentialVariation σ Vi r₀))]
          dsimp only [Vi]
          rw [hχr₀, zero_smul, inner_zero_left]
        have hV0' : inner ℝ (variationField I (exponentialVariation I σ Vi) 0)
            (curveVelocity I (exponentialVariation I σ Vi 0) 0) = 0 := by
          rw [hgen_vel 0 _ hzero _ (heq_of_eq (variationField_exponentialVariation σ Vi 0))]
          dsimp only [Vi]
          rw [hχ0, one_smul, ← hEf_i₀ 0, hEf_inner i i₀ 0]
          simp only [hi, ↓reduceIte]
        have hint0 : ∫ t in (0 : ℝ)..r₀,
            inner ℝ (variationField I (exponentialVariation I σ Vi) t)
              (acceleration (leviCivitaConnection I M) (exponentialVariation I σ Vi 0) t) = 0 := by
          have hzero_int : ∀ t, inner ℝ (variationField I (exponentialVariation I σ Vi) t)
              (acceleration (leviCivitaConnection I M) (exponentialVariation I σ Vi 0) t) = 0 :=
            fun t ↦ hgen_acc t _ hzero _ ((isGeodesicCurve_iff.mp hσ_geo).2 t)
          simp only [hzero_int, intervalIntegral.integral_zero]
        rw [hVr, hV0', hint0, sub_zero, sub_zero]
      have hσ_uIoo : IsGeodesicCurveOn I σ (uIoo 0 r₀) := by
        rw [uIoo_of_le hr₀_pos.le]
        exact (isGeodesicCurveOn_univ.mpr hσ_geo).mono isOpen_Ioo.uniqueDiffOn (subset_univ _)
      have hEi_dd0 : HasDerivAt (deriv Ei) (geodesicIndexForm I σ Vi Vi 0 r₀) 0 := by
        rw [hEi_eq]
        exact hasDerivAt_deriv_energy_exponentialVariation hσ_uIoo
          fun t _ ↦ (hVi_sm t).of_le (by simp)
      let qi : ℝ → ℝ := fun s ↦ Real.sqrt (2 * r₀ * Ei s)
      have hqi_pos_ev : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < 2 * r₀ * Ei s := by
        have hcont : ContinuousAt (fun s ↦ 2 * r₀ * Ei s) 0 :=
          (continuous_const.mul hEi_sm.continuous).continuousAt
        exact hcont.eventually (Ioi_mem_nhds (by dsimp only; rw [hEi0]; positivity))
      have hqi_d_ev : ∀ᶠ s in 𝓝 (0 : ℝ),
          HasDerivAt qi (r₀ * deriv Ei s / Real.sqrt (2 * r₀ * Ei s)) s := by
        filter_upwards [hqi_pos_ev] with s hs
        have harg : HasDerivAt (fun q ↦ 2 * r₀ * Ei q) (2 * r₀ * deriv Ei s) s :=
          (hEi_sm.differentiable (by simp) s).hasDerivAt.const_mul (2 * r₀)
        refine (harg.sqrt hs.ne').congr_deriv ?_
        field_simp [Real.sqrt_ne_zero'.mpr hs]
      have hqi_d0 : HasDerivAt qi 0 0 := by
        have h0 := hqi_d_ev.self_of_nhds
        rwa [hEi_d0.deriv, mul_zero, zero_div] at h0
      have hqi_dd0 : HasDerivAt (deriv qi) (geodesicIndexForm I σ Vi Vi 0 r₀) 0 := by
        have hder_ev : deriv qi =ᶠ[𝓝 (0 : ℝ)]
            fun s ↦ r₀ * deriv Ei s / Real.sqrt (2 * r₀ * Ei s) := by
          filter_upwards [hqi_d_ev] with s hs; exact hs.deriv
        have hnum : HasDerivAt (fun s ↦ r₀ * deriv Ei s)
            (r₀ * geodesicIndexForm I σ Vi Vi 0 r₀) 0 := hEi_dd0.const_mul r₀
        have hden : DifferentiableAt ℝ (fun s ↦ Real.sqrt (2 * r₀ * Ei s)) 0 :=
          ((hEi_sm.differentiable (by simp) 0).hasDerivAt.const_mul (2 * r₀)).sqrt
            (by rw [hEi0]; positivity) |>.differentiableAt
        have hden0 : Real.sqrt (2 * r₀ * Ei 0) = r₀ := by
          rw [hEi0, show 2 * r₀ * (r₀ / 2) = r₀ ^ 2 by ring, Real.sqrt_sq hr₀_pos.le]
        have hdiv := hnum.div hden.hasDerivAt (by rw [hden0]; exact hr₀_pos.ne')
        refine (hdiv.congr_of_eventuallyEq hder_ev).congr_deriv ?_
        rw [hEi_d0.deriv, mul_zero, zero_mul, sub_zero, hden0]
        field_simp [hr₀_pos.ne']
      have hgη_qi : g ∘ η =ᶠ[𝓝 (0 : ℝ)] qi := hgη_ev
      have hgη_d0 : HasDerivAt (g ∘ η) 0 0 := hqi_d0.congr_of_eventuallyEq hgη_qi
      have hgη_dd0 : HasDerivAt (deriv (g ∘ η)) (geodesicIndexForm I σ Vi Vi 0 r₀) 0 := by
        refine hqi_dd0.congr_of_eventuallyEq ?_
        filter_upwards [hgη_qi.eventuallyEq_nhds] with s hs; exact hs.deriv_eq
      have hhess_eq : hessian I g p (b i) (b i) =
          ∫ t in (0 : ℝ)..r₀, (deriv χ t ^ 2 - χ t ^ 2 *
            inner ℝ ((leviCivitaConnection I M).curvatureTensor (σ t) (Eframe i t)
              (curveVelocity I σ t) (curveVelocity I σ t)) (Eframe i t)) := by
        rw [h1.unique hgη_dd0, geodesicIndexForm_eq_integral_alongCurve isOpen_univ (subset_univ _)
          (hVi_sm.of_le (by simp)).contMDiffOn (hVi_sm.of_le (by simp)).contMDiffOn]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        have hEf_coord : DifferentiableAt ℝ (sectionCoord ℝ (F := E) σ (Eframe i) (σ t)) t :=
          differentiableAt_sectionCoord σ (Eframe i) ((hEf_sm i t).mdifferentiableAt (by simp))
            (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
        have hDtVi : alongCurve (leviCivitaConnection I M) σ Vi t = deriv χ t • Eframe i t := by
          have hdχ : DifferentiableWithinAt ℝ χ univ t :=
            (hχ_sm.differentiable (by simp) t).differentiableWithinAt
          simpa only [alongCurveWithin_univ, derivWithin_univ, hEf_par i t, smul_zero,
            add_zero] using
            alongCurveWithin_smul (leviCivitaConnection I M) σ (Eframe i) χ univ
              hdχ hEf_coord.differentiableWithinAt
        have hnorm_Ef : inner ℝ (Eframe i t) (Eframe i t) = 1 := by
          simpa only [↓reduceIte] using hEf_inner i i t
        rw [hDtVi, real_inner_smul_left, real_inner_smul_right, hnorm_Ef]
        dsimp only [Vi]
        simp only [map_smul, LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right]
        ring
      exact ⟨hη_geo, hη0, hη_vel0, by simpa [hi] using hgη_d0, fun hi' ↦ absurd hi' hi,
        fun _ ↦ hhess_eq⟩
  have hgrad_inner : ∀ i : uFin, inner ℝ (mgradient I g p) (b i) = if i = i₀ then -1 else 0 := by
    intro i
    obtain ⟨hη_geo, hη0, hη_vel0, hgη_d0, -⟩ := htangent_calc i
    have hcomp : HasDerivAt (g ∘ fun s : ℝ ↦ riemannianExp I M p (s • b i))
        (inner ℝ (mgradient I g p) (b i)) 0 := by
      have hg_md : MDifferentiableAt I 𝓘(ℝ) g p := hg_sm.mdifferentiableAt (by simp)
      have hη_md : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s : ℝ ↦ riemannianExp I M p (s • b i)) 0 :=
        (hη_geo.contMDiff_infty (0 : ℝ)).mdifferentiableAt (by simp)
      have hhm := hasMFDerivAt_iff_hasFDerivAt.mp
        ((hη0 ▸ hg_md).hasMFDerivAt.comp (0 : ℝ) hη_md.hasMFDerivAt)
      refine hasDerivAt_iff_hasFDerivAt.mpr
        (hhm.congr_fderiv (ContinuousLinearMap.ext fun x : ℝ ↦ ?_))
      have h1 : (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ ↦ riemannianExp I M p (s • b i)) 0)
          (x : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) =
          x • curveVelocity I (fun s : ℝ ↦ riemannianExp I M p (s • b i)) 0 := by
        calc (mfderiv 𝓘(ℝ, ℝ) I _ 0) (x : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))
            = (mfderiv 𝓘(ℝ, ℝ) I _ 0) (x • (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))) :=
              congrArg _ ((smul_eq_mul x 1).trans (mul_one x)).symm
          _ = x • curveVelocity I _ 0 := by rw [map_smul, curveVelocity_apply]; rfl
      let η : ℝ → M := fun s ↦ riemannianExp I M p (s • b i)
      change (mfderiv I 𝓘(ℝ) g (η 0))
          ((mfderiv 𝓘(ℝ, ℝ) I η 0) (x : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))) =
        x • inner ℝ (mgradient I g p) (b i)
      have hmvf : (mfderiv I 𝓘(ℝ) g (η 0))
          ((mfderiv 𝓘(ℝ, ℝ) I η 0) (x : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))) =
          mvfderiv I g (η 0) (x • curveVelocity I η 0) := by
        rw [h1]; rfl
      rw [hmvf, map_smul]
      have hcast : ∀ (q : M) (hq : q = p) (v' : TangentSpace I q),
          mvfderiv I g q v' = mvfderiv I g p (hq ▸ v') := fun q hq v' ↦ by subst hq; rfl
      rw [hcast _ hη0 _, hη_vel0, inner_mgradient]
    exact hcomp.unique hgη_d0
  have hgrad_eq : mgradient I g p = -b i₀ := by
    rw [← b.sum_repr' (mgradient I g p), Finset.sum_eq_single i₀]
    · rw [real_inner_comm (mgradient I g p) (b i₀), hgrad_inner i₀]
      simp
    · intro j _ hj
      rw [real_inner_comm (mgradient I g p) (b j), hgrad_inner j]
      simp [hj]
    · intro hni; exact absurd (Finset.mem_univ i₀) hni
  have hgrad_norm : ‖mgradient I g p‖ = 1 := by
    rw [hgrad_eq, norm_neg, b.norm_eq_one]
  refine ⟨g, hg_sm, hg_p, hg_ge, hgrad_norm, ?_⟩
  have hlap_eq : laplaceBeltrami I g p =
      ∑ i ∈ rest, ∫ t in (0 : ℝ)..r₀, (deriv χ t ^ 2 - χ t ^ 2 *
        inner ℝ ((leviCivitaConnection I M).curvatureTensor (σ t) (Eframe i t)
          (curveVelocity I σ t) (curveVelocity I σ t)) (Eframe i t)) := by
    rw [laplaceBeltrami_eq_sum_hessian I g p b,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
      (htangent_calc i₀).2.2.2.2.1 rfl, zero_add]
    exact Finset.sum_congr rfl fun i hi ↦ (htangent_calc i).2.2.2.2.2 hi
  by_cases hm_eq_one : m = 1
  · have hdim1_r : (Module.finrank ℝ E : ℝ) = 1 := by
      have h1 : (1 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hdim_pos
      linarith
    have hdim1 : Module.finrank ℝ E = 1 := by exact_mod_cast hdim1_r
    have hcard1 : Fintype.card uFin = 1 := by
      rw [hcard_uFin, TauCeti.finrank_tangentSpace (I := I) p, hdim1]
    have hrest_empty : rest = ∅ := by
      rw [← Finset.card_eq_zero, Finset.card_erase_of_mem (Finset.mem_univ i₀),
        Finset.card_univ, hcard1]
    have hgrad_φ : mgradient I φ p = 0 := hm_eq (by linarith) p
    simp only [hm_eq_one, ↓reduceIte]
    rw [weightedLaplacian_def, hlap_eq, hrest_empty, Finset.sum_empty,
      hgrad_φ, inner_zero_left, sub_zero]
  · simp only [hm_eq_one, ↓reduceIte]
    have hχ_int' : ∫ t in (0 : ℝ)..r₀, ((m - 1) * deriv χ t ^ 2 + K * χ t ^ 2) =
        (m - 1) * modelCotangent (-K / (m - 1)) r₀ := by
      simpa only [hm_eq_one, ↓reduceIte] using hχ_int
    have hRic_seg : ∀ t ∈ Icc 0 r₀, ∀ (v : TangentSpace I (σ t)),
        -K * ‖v‖ ^ 2 ≤ bakryEmeryRicciDim I φ (m - (Module.finrank ℝ E : ℝ)) (σ t) v v := by
      intro t ht v
      have hmem : σ t ∈ Metric.closedBall x₀ r₀ := by
        rw [Metric.mem_closedBall, dist_comm]
        have hσ_c1 : ContMDiffOn 𝓘(ℝ, ℝ) I 1 σ (Icc t r₀) :=
          (hσ_smooth.of_le (by simp)).contMDiffOn
        have hed : edist x₀ (σ t) ≤ ENNReal.ofReal (r₀ - t) := by
          rw [← hσ_r₀, edist_comm]
          calc edist (σ t) (σ r₀)
              ≤ pathELength I σ t r₀ := IsRiemannianManifold.edist_le_pathELength hσ_c1 ht.2
            _ = ENNReal.ofReal (r₀ - t) :=
                pathELength_eq_of_norm_curveVelocity_eq_one fun s _ ↦ hσ_speed s
        rw [edist_dist] at hed
        have hle := (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr ht.2)).mp hed
        linarith [ht.1]
      exact hRic (σ t) hmem v
    exact weighted_calabi_integral_bound hφ hr₀_pos hm hm_eq
      hσ_geo hσ_0 hσ_vel0 hσ_speed hRic_seg b i₀ hb_i₀ hcard_uFin Eframe hEf_sm hEf_inner hEf_i₀
      hχ_sm hχ0 hχr₀ hχ_int' hgrad_eq hlap_eq

/-- **Calabi smooth distance barrier under a synthetic `m`-Bakry–Émery Ricci lower bound.**
On a complete boundaryless `C^∞` Riemannian manifold `(M, g)` with `C²` potential `φ : M → ℝ`
and synthetic dimension `m ≥ n = dim M` (with `∇φ ≡ 0` when `m = n`) satisfying
`Ric_φ^{m - n} ≥ -K g` (`K ≥ 0`), at any point `p ≠ x₀` there exists a `C^∞` upper support
function `g` for `dist x₀` at `p` with `‖∇g(p)‖ = 1` and
`Δ_φ g(p) ≤ (if m = 1 then 0 else (m - 1) * modelCotangent (-K / (m - 1)) (dist x₀ p))`. -/
theorem exists_smooth_upperBarrier_dist_of_bakryEmeryRicciDim_ge [CompleteSpace M]
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 2 φ)
    {m K : ℝ} (hm : (Module.finrank ℝ E : ℝ) ≤ m)
    (hm_eq : (Module.finrank ℝ E : ℝ) = m → ∀ x : M, mgradient I φ x = 0)
    (hK : 0 ≤ K)
    (hRic : ∀ (x : M) (v : TangentSpace I x),
      -K * ‖v‖ ^ 2 ≤ bakryEmeryRicciDim I φ (m - (Module.finrank ℝ E : ℝ)) x v v)
    {x₀ p : M} (hp : p ≠ x₀) :
    ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) ∞ g p ∧ g p = dist x₀ p ∧
      (∀ᶠ x in 𝓝 p, dist x₀ x ≤ g x) ∧
      ‖mgradient I g p‖ = 1 ∧
      weightedLaplacian I φ g p ≤
        (if m = 1 then 0 else (m - 1) * modelCotangent (-K / (m - 1)) (dist x₀ p)) :=
  exists_smooth_upperBarrier_dist_of_bakryEmeryRicciDim_ge_on_closedBall hφ hm hm_eq hK hp
    fun x _ v ↦ hRic x v

/-- **Elementary algebraic form of the Calabi weighted distance barrier on a closed ball.**
Variant of `exists_smooth_upperBarrier_dist_add_sqrt_of_bakryEmeryRicciDim_ge` requiring
`Ric_φ^{m - n} ≥ -K g` only on `Metric.closedBall x₀ (dist x₀ p)`. -/
theorem exists_smooth_upperBarrier_dist_add_sqrt_of_bakryEmeryRicciDim_ge_on_closedBall
    [CompleteSpace M]
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 2 φ)
    {m K : ℝ} (hm : (Module.finrank ℝ E : ℝ) ≤ m)
    (hm_eq : (Module.finrank ℝ E : ℝ) = m → ∀ x : M, mgradient I φ x = 0)
    (hK : 0 ≤ K)
    {x₀ p : M} (hp : p ≠ x₀)
    (hRic : ∀ x ∈ Metric.closedBall x₀ (dist x₀ p), ∀ (v : TangentSpace I x),
      -K * ‖v‖ ^ 2 ≤ bakryEmeryRicciDim I φ (m - (Module.finrank ℝ E : ℝ)) x v v) :
    ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) ∞ g p ∧ g p = dist x₀ p ∧
      (∀ᶠ x in 𝓝 p, dist x₀ x ≤ g x) ∧
      ‖mgradient I g p‖ = 1 ∧
      weightedLaplacian I φ g p ≤ (m - 1) / dist x₀ p + Real.sqrt ((m - 1) * K) := by
  obtain ⟨g, hg_sm, hg_p, hg_ge, hg_grad, hg_lap⟩ :=
    exists_smooth_upperBarrier_dist_of_bakryEmeryRicciDim_ge_on_closedBall hφ hm hm_eq hK hp hRic
  refine ⟨g, hg_sm, hg_p, hg_ge, hg_grad, hg_lap.trans ?_⟩
  by_cases hm1 : m = 1
  · simp [hm1]
  · simp only [hm1, ↓reduceIte]
    have hr₀ : 0 < dist x₀ p := dist_pos.mpr hp.symm
    have hdim_pos : 1 ≤ Module.finrank ℝ E := by
      have hexp : expDomain I M p = univ := expDomain_eq_univ_of_completeSpace p
      obtain ⟨w, hw_exp, -⟩ := exists_riemannianExp_eq_and_norm_eq_dist hexp x₀
      have hne : w ≠ 0 := fun h ↦ by rw [h, riemannianExp_zero] at hw_exp; exact hp hw_exp
      have hpt : 0 < Module.finrank ℝ (TangentSpace I p) := Module.finrank_pos_iff.mpr ⟨⟨w, 0, hne⟩⟩
      rwa [TauCeti.finrank_tangentSpace (I := I) p] at hpt
    have hm_gt : 1 < m := lt_of_le_of_ne (le_trans (by exact_mod_cast hdim_pos) hm) (Ne.symm hm1)
    have hm1_pos : 0 < m - 1 := sub_pos.mpr hm_gt
    have hcot := modelCotangent_neg_le_inv_add_sqrt (div_nonneg hK hm1_pos.le) hr₀
    have hmul := mul_le_mul_of_nonneg_left hcot hm1_pos.le
    rw [← neg_div] at hmul
    refine hmul.trans_eq ?_
    rw [mul_add, ← div_eq_mul_inv]
    congr 1
    calc (m - 1) * Real.sqrt (K / (m - 1))
        = Real.sqrt ((m - 1) ^ 2) * Real.sqrt (K / (m - 1)) := by rw [Real.sqrt_sq hm1_pos.le]
      _ = Real.sqrt ((m - 1) ^ 2 * (K / (m - 1))) :=
            (Real.sqrt_mul (sq_nonneg _) _).symm
      _ = Real.sqrt ((m - 1) * K) := by congr 1; field_simp [hm1_pos.ne']

/-- **Elementary algebraic form of the Calabi weighted distance barrier.**
Under the hypotheses of `exists_smooth_upperBarrier_dist_of_bakryEmeryRicciDim_ge`, the upper
barrier satisfies the algebraic Laplacian bound
`Δ_φ g(p) ≤ (m - 1) / dist x₀ p + √((m - 1) * K)`. -/
theorem exists_smooth_upperBarrier_dist_add_sqrt_of_bakryEmeryRicciDim_ge [CompleteSpace M]
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 2 φ)
    {m K : ℝ} (hm : (Module.finrank ℝ E : ℝ) ≤ m)
    (hm_eq : (Module.finrank ℝ E : ℝ) = m → ∀ x : M, mgradient I φ x = 0)
    (hK : 0 ≤ K)
    (hRic : ∀ (x : M) (v : TangentSpace I x),
      -K * ‖v‖ ^ 2 ≤ bakryEmeryRicciDim I φ (m - (Module.finrank ℝ E : ℝ)) x v v)
    {x₀ p : M} (hp : p ≠ x₀) :
    ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) ∞ g p ∧ g p = dist x₀ p ∧
      (∀ᶠ x in 𝓝 p, dist x₀ x ≤ g x) ∧
      ‖mgradient I g p‖ = 1 ∧
      weightedLaplacian I φ g p ≤ (m - 1) / dist x₀ p + Real.sqrt ((m - 1) * K) :=
  exists_smooth_upperBarrier_dist_add_sqrt_of_bakryEmeryRicciDim_ge_on_closedBall hφ hm hm_eq hK hp
    fun x _ v ↦ hRic x v

end CalabiDistanceBarrier

/-! ### 4. Concrete positive and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)` with `φ = 0`, `m = 2`, `K = 0`:
there exists a `C^∞` upper support function `g` for `dist 0` at `p = (1, 0)` satisfying
`g p = 1`, `‖∇g(p)‖ = 1`, and `Δ_0 g(p) ≤ 1`. -/
theorem exists_smooth_upperBarrier_dist_euclidean_witness :
    let E2 := EuclideanSpace ℝ (Fin 2)
    let p : E2 := EuclideanSpace.single 0 1
    ∃ g : E2 → ℝ, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ) ∞ g p ∧ g p = 1 ∧
      (∀ᶠ x in 𝓝 p, dist (0 : E2) x ≤ g x) ∧
      ‖mgradient 𝓘(ℝ, E2) g p‖ = 1 ∧
      weightedLaplacian 𝓘(ℝ, E2) (0 : E2 → ℝ) g p ≤ 1 := by
  intro E2 p
  have hp_ne : p ≠ (0 : E2) := by
    intro h
    have := congrArg (fun v : E2 ↦ v 0) h
    simp [p] at this
  have hdist : dist (0 : E2) p = 1 := by
    rw [dist_zero_left]
    simpa only [p, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one 0
  have hm_eq_n : (Module.finrank ℝ E2 : ℝ) = 2 := by rw [finrank_euclideanSpace_fin]; norm_num
  have hRic : ∀ (x : E2) (v : TangentSpace 𝓘(ℝ, E2) x),
      -(0 : ℝ) * ‖v‖ ^ 2 ≤ bakryEmeryRicciDim 𝓘(ℝ, E2) (0 : E2 → ℝ)
        (2 - (Module.finrank ℝ E2 : ℝ)) x v v := fun x v ↦ by
    rw [hm_eq_n, sub_self, neg_zero, zero_mul, bakryEmeryRicciDim_apply,
      show (0 : E2 → ℝ) = fun _ ↦ 0 from rfl, bakryEmeryRicci_const,
      ricciTensor_leviCivitaConnection_model_space x, mvfderiv_const]
    simp
  obtain ⟨g, hg_sm, hg_p, hg_ge, hg_grad, hg_lap⟩ :=
    exists_smooth_upperBarrier_dist_add_sqrt_of_bakryEmeryRicciDim_ge (I := 𝓘(ℝ, E2))
      (φ := (0 : E2 → ℝ)) contMDiff_const (m := 2) (K := 0) (by rw [hm_eq_n])
      (fun _ x ↦ by simp) le_rfl hRic hp_ne
  have hbound : (2 - 1 : ℝ) / 1 + Real.sqrt ((2 - 1) * 0) = 1 := by norm_num
  rw [hdist] at hg_p hg_lap
  rw [hbound] at hg_lap
  exact ⟨g, hg_sm, hg_p, hg_ge, hg_grad, hg_lap⟩

/-- Sharpness witness on `EuclideanSpace ℝ (Fin 2)`: no `C^∞` upper support function `g` for
`dist 0` at `p = (1, 0)` can satisfy `Δ g(p) < 1`, confirming equality sharpness in the Calabi
barrier bound at `m = 2, K = 0`. -/
theorem not_exists_smooth_upperBarrier_dist_lt_euclidean :
    let E2 := EuclideanSpace ℝ (Fin 2)
    let p : E2 := EuclideanSpace.single 0 1
    ¬ ∃ g : E2 → ℝ, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ) ∞ g p ∧ g p = 1 ∧
      (∀ᶠ x in 𝓝 p, dist (0 : E2) x ≤ g x) ∧
      laplaceBeltrami 𝓘(ℝ, E2) g p < 1 := by
  intro E2 p ⟨g, hg_sm, hg_p, hg_ge, hg_lt⟩
  have hp_ne : p ≠ (0 : E2) := by
    intro h
    have := congrArg (fun v : E2 ↦ v 0) h
    simp [p] at this
  have hnorm_p : ‖p‖ = 1 := by
    simpa only [p, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one 0
  let normFn : E2 → ℝ := fun x ↦ ‖x‖
  have hnorm_cd : ContDiffAt ℝ ∞ normFn p := contDiffAt_norm ℝ hp_ne
  have hnorm_sm : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ) 2 normFn p :=
    (hnorm_cd.contMDiffAt).of_le (by simp)
  have hle : normFn ≤ᶠ[𝓝 p] g := by
    filter_upwards [hg_ge] with x hx
    simpa [normFn, dist_zero_left] using hx
  have hlap_le : laplaceBeltrami 𝓘(ℝ, E2) normFn p ≤ laplaceBeltrami 𝓘(ℝ, E2) g p :=
    laplaceBeltrami_le_laplaceBeltrami_of_eventuallyLE hnorm_sm (hg_sm.of_le (by simp))
      BoundarylessManifold.isInteriorPoint hle (by simp [normFn, hnorm_p, hg_p])
  have hgrad_diff : DifferentiableAt ℝ (∇ normFn) p :=
    (hnorm_cd.gradient_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hlap_norm : laplaceBeltrami 𝓘(ℝ, E2) normFn p = 1 := by
    rw [laplaceBeltrami_eq_laplacian_of_differentiableAt_gradient hgrad_diff]
    have hcomp := (contDiffAt_id (𝕜 := ℝ) (x := ‖p‖)).laplacian_comp_norm (E := E2) hp_ne
    rw [hnorm_p, deriv_id', deriv_const', finrank_euclideanSpace_fin] at hcomp
    norm_num at hcomp
    exact hcomp
  linarith

end Witnesses

end Geometry.Riemannian

end
