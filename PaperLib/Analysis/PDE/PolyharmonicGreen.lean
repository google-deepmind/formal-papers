module

public import PaperLib.Analysis.Harmonic.Polyharmonic
public import PaperLib.Analysis.PDE.Biharmonic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

import PaperLib.Geometry.MeasureTheory.EssentialBoundary
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Polyharmonic Unit-Ball Green Identities and Radial–Harmonic Formulas

Develops higher-order polyharmonic energy density `polyharmonicGradSq`, bilinear pairing
`polyharmonicGradInner`, higher-order Green identities, Dirichlet orthogonality, variational
minimality, and equality characterization on the Euclidean unit ball `Metric.ball 0 1` (with
`volume.toSphere`), built over `InnerProductSpace.iteratedLaplacian` from
`PaperLib.Analysis.Harmonic.Polyharmonic`, together with Euler's homogeneous function theorem
and the exact radial-times-harmonic Laplacian and radial-derivative identities.

## Main declarations

- `TauCeti.PDE.iteratedLaplacian_add_apply`, `TauCeti.PDE.iteratedLaplacian_sub_apply`,
  `TauCeti.PDE.iteratedLaplacian_const_smul_apply`, `TauCeti.PDE.iteratedLaplacian_const_mul_apply`,
  `TauCeti.PDE.iteratedLaplacian_sub_eq_zero_of_eq`.
- `TauCeti.PDE.polyharmonicGradSq`, `TauCeti.PDE.polyharmonicGradInner`,
  `TauCeti.PDE.polyharmonicGradSq_polarization`, `TauCeti.PDE.continuousOn_polyharmonicGradInner`,
  `TauCeti.PDE.continuousOn_polyharmonicGradSq`.
- `TauCeti.PDE.radialDeriv`, `TauCeti.PDE.green_first_identity_unitBall`,
  `TauCeti.PDE.green_second_identity_unitBall`.
- `TauCeti.PDE.integral_unitBall_polyharmonicGradInner`,
  `TauCeti.PDE.integral_unitBall_polyharmonicGradSq_of_polyharmonic`,
  `TauCeti.PDE.integral_unitBall_polyharmonicGradInner_eq_zero`,
  `TauCeti.PDE.integral_unitBall_polyharmonicGradSq_eq_add`,
  `TauCeti.PDE.integral_unitBall_polyharmonicGradSq_ge`,
  `TauCeti.PDE.integral_unitBall_polyharmonicGradSq_eq_iff`.
- `TauCeti.PDE.fderiv_apply_self_of_homogeneous`, `TauCeti.PDE.radialDeriv_of_homogeneous`,
  `TauCeti.PDE.gradient_comp_norm_sq`, `TauCeti.PDE.radialDeriv_radial_mul_of_homogeneous`,
  `TauCeti.PDE.laplacian_radial_mul_of_homogeneous`,
  `TauCeti.PDE.laplacian_radial_mul_harmonic`.
- `TauCeti.PDE.iteratedLaplacian_two_affine_one_sub_norm_sq`,
  `TauCeti.PDE.integral_unitBall_polyharmonicGradSq_two_one_sub_norm_sq`,
  `TauCeti.PDE.laplacian_norm_sq_mul_coord`, `TauCeti.PDE.radialDeriv_norm_sq_mul_coord`,
  `TauCeti.PDE.not_iteratedLaplacian_two_norm_pow_four`.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace Laplacian MeasureTheory Metric PaperLib.Analysis.PDE Set
  TopologicalSpace
open PaperLib.Geometry.MeasureTheory
open scoped ContDiff ENNReal Gradient RealInnerProductSpace Topology

private lemma withTop_add_le (a b c : ℕ) (h : a + b ≤ c) :
    (a : WithTop ℕ∞) + (b : WithTop ℕ∞) ≤ (c : WithTop ℕ∞) := by
  rw [show (a : WithTop ℕ∞) + (b : WithTop ℕ∞) = ((a + b : ℕ) : WithTop ℕ∞) by push_cast; rfl]
  exact_mod_cast h

/-! ### 1. Pointwise Iterated Laplacian Helpers and Polyharmonic Energy Densities -/

section IteratedLaplacian

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pointwise additivity of `InnerProductSpace.iteratedLaplacian k` for `C^{2k}` functions
at `x`. -/
theorem iteratedLaplacian_add_apply {u v : E → F} {x : E} (k : ℕ)
    (hu : ContDiffAt ℝ (2 * k : ℕ) u x) (hv : ContDiffAt ℝ (2 * k : ℕ) v x) :
    iteratedLaplacian k (u + v) x = iteratedLaplacian k u x + iteratedLaplacian k v x :=
  (iteratedLaplacian_add_nhds (m := k) hu hv).self_of_nhds

/-- Pointwise subtraction of `InnerProductSpace.iteratedLaplacian k` for `C^{2k}` functions
at `x`. -/
theorem iteratedLaplacian_sub_apply {u v : E → F} {x : E} (k : ℕ)
    (hu : ContDiffAt ℝ (2 * k : ℕ) u x) (hv : ContDiffAt ℝ (2 * k : ℕ) v x) :
    iteratedLaplacian k (u - v) x = iteratedLaplacian k u x - iteratedLaplacian k v x :=
  (iteratedLaplacian_sub_nhds (m := k) hu hv).self_of_nhds

/-- Pointwise vanishing of `InnerProductSpace.iteratedLaplacian k (v - u)` whenever `v` and `u`
are `C^{m + 1}` on an open set `U ∋ x`, `2 * k ≤ m`, and `Δ^k v x = Δ^k u x`. -/
theorem iteratedLaplacian_sub_eq_zero_of_eq {m k : ℕ} {U : Set E} (hU : IsOpen U) {u v : E → F}
    (hu : ContDiffOn ℝ (m + 1 : ℕ) u U) (hv : ContDiffOn ℝ (m + 1 : ℕ) v U)
    {x : E} (hx : x ∈ U) (hk : 2 * k ≤ m)
    (heq : iteratedLaplacian k v x = iteratedLaplacian k u x) :
    iteratedLaplacian k (v - u) x = 0 := by
  have hle : ((2 * k : ℕ) : WithTop ℕ∞) ≤ ((m + 1 : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast (by omega : 2 * k ≤ m + 1)
  rw [iteratedLaplacian_sub_apply k ((hv.contDiffAt (hU.mem_nhds hx)).of_le hle)
    ((hu.contDiffAt (hU.mem_nhds hx)).of_le hle), heq, sub_self]

/-- Pointwise scalar homogeneity of `InnerProductSpace.iteratedLaplacian k` for `C^{2k}` functions
at `x`. -/
theorem iteratedLaplacian_const_smul_apply {u : E → F} {x : E} (k : ℕ) (c : ℝ)
    (hu : ContDiffAt ℝ (2 * k : ℕ) u x) :
    iteratedLaplacian k (c • u) x = c • iteratedLaplacian k u x :=
  (iteratedLaplacian_smul_nhds (m := k) c hu).self_of_nhds

/-- Pointwise scalar multiplication of `InnerProductSpace.iteratedLaplacian k` for scalar
functions. -/
theorem iteratedLaplacian_const_mul_apply {u : E → ℝ} {x : E} (k : ℕ) (c : ℝ)
    (hu : ContDiffAt ℝ (2 * k : ℕ) u x) :
    iteratedLaplacian k (fun y ↦ c * u y) x = c * iteratedLaplacian k u x :=
  iteratedLaplacian_const_smul_apply k c hu

end IteratedLaplacian

section PolyharmonicDensity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Higher-order polyharmonic energy density `|∇^k u(x)|^2`, equal to `(Δ^{k/2} u(x))^2` for even
`k` and `‖∇ (Δ^{(k-1)/2} u)(x)‖^2` for odd `k`. -/
def polyharmonicGradSq (k : ℕ) (u : E → ℝ) (x : E) : ℝ :=
  if Even k then (iteratedLaplacian (k / 2) u x) ^ 2 else ‖∇ (iteratedLaplacian (k / 2) u) x‖ ^ 2

theorem polyharmonicGradSq_def (k : ℕ) (u : E → ℝ) (x : E) :
    polyharmonicGradSq k u x = if Even k then (iteratedLaplacian (k / 2) u x) ^ 2
      else ‖∇ (iteratedLaplacian (k / 2) u) x‖ ^ 2 := rfl

@[simp, grind =] theorem polyharmonicGradSq_two_mul (q : ℕ) (u : E → ℝ) (x : E) :
    polyharmonicGradSq (2 * q) u x = (iteratedLaplacian q u x) ^ 2 := by simp [polyharmonicGradSq]

@[simp, grind =] theorem polyharmonicGradSq_two_mul_add_one (q : ℕ) (u : E → ℝ) (x : E) :
    polyharmonicGradSq (2 * q + 1) u x = ‖∇ (iteratedLaplacian q u) x‖ ^ 2 := by
  have hodd : ¬ Even (2 * q + 1) := by rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one q
  simp [polyharmonicGradSq, hodd, show (2 * q + 1) / 2 = q by omega]

theorem polyharmonicGradSq_nonneg (k : ℕ) (u : E → ℝ) (x : E) : 0 ≤ polyharmonicGradSq k u x := by
  unfold polyharmonicGradSq; split_ifs <;> positivity

/-- Higher-order polyharmonic bilinear pairing `⟨∇^k u(x), ∇^k v(x)⟩`. -/
def polyharmonicGradInner (k : ℕ) (u v : E → ℝ) (x : E) : ℝ :=
  if Even k then iteratedLaplacian (k / 2) u x * iteratedLaplacian (k / 2) v x
  else ⟪∇ (iteratedLaplacian (k / 2) u) x, ∇ (iteratedLaplacian (k / 2) v) x⟫_ℝ

theorem polyharmonicGradInner_def (k : ℕ) (u v : E → ℝ) (x : E) :
    polyharmonicGradInner k u v x =
      if Even k then iteratedLaplacian (k / 2) u x * iteratedLaplacian (k / 2) v x
      else ⟪∇ (iteratedLaplacian (k / 2) u) x, ∇ (iteratedLaplacian (k / 2) v) x⟫_ℝ := rfl

@[simp, grind =] theorem polyharmonicGradInner_two_mul (q : ℕ) (u v : E → ℝ) (x : E) :
    polyharmonicGradInner (2 * q) u v x = iteratedLaplacian q u x * iteratedLaplacian q v x := by
  simp [polyharmonicGradInner]

@[simp, grind =] theorem polyharmonicGradInner_two_mul_add_one (q : ℕ) (u v : E → ℝ) (x : E) :
    polyharmonicGradInner (2 * q + 1) u v x =
      ⟪∇ (iteratedLaplacian q u) x, ∇ (iteratedLaplacian q v) x⟫_ℝ := by
  have hodd : ¬ Even (2 * q + 1) := by rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one q
  simp [polyharmonicGradInner, hodd, show (2 * q + 1) / 2 = q by omega]

@[simp, grind =] theorem polyharmonicGradInner_self (k : ℕ) (u : E → ℝ) (x : E) :
    polyharmonicGradInner k u u x = polyharmonicGradSq k u x := by
  unfold polyharmonicGradInner polyharmonicGradSq
  split_ifs <;> [ring; exact real_inner_self_eq_norm_sq _]

theorem polyharmonicGradInner_comm (k : ℕ) (u v : E → ℝ) (x : E) :
    polyharmonicGradInner k u v x = polyharmonicGradInner k v u x := by
  unfold polyharmonicGradInner; split_ifs <;> [exact mul_comm _ _; exact real_inner_comm _ _]

/-- Pointwise left additivity of `polyharmonicGradInner k` for `C^k` functions at `x`. -/
theorem polyharmonicGradInner_add_left {u₁ u₂ v : E → ℝ} {x : E} (k : ℕ)
    (hu₁ : ContDiffAt ℝ k u₁ x) (hu₂ : ContDiffAt ℝ k u₂ x) :
    polyharmonicGradInner k (u₁ + u₂) v x =
      polyharmonicGradInner k u₁ v x + polyharmonicGradInner k u₂ v x := by
  rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
  · simp only [polyharmonicGradInner_two_mul]
    rw [iteratedLaplacian_add_apply q (by exact_mod_cast hu₁) (by exact_mod_cast hu₂), add_mul]
  · simp only [polyharmonicGradInner_two_mul_add_one]
    have hle : ((2 * q : ℕ) : WithTop ℕ∞) ≤ ((2 * q + 1 : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast (by omega : 2 * q ≤ 2 * q + 1)
    have h1 := withTop_add_le 1 (2 * q) (2 * q + 1) (by omega)
    have hgrad : ∇ (iteratedLaplacian q (u₁ + u₂)) x =
        ∇ (iteratedLaplacian q u₁ + iteratedLaplacian q u₂) x := by
      simp only [gradient,
        (iteratedLaplacian_add_nhds (m := q) (hu₁.of_le hle) (hu₂.of_le hle)).fderiv_eq]
    rw [hgrad, TauCeti.gradient_add ((hu₁.iteratedLaplacian h1).differentiableAt one_ne_zero)
      ((hu₂.iteratedLaplacian h1).differentiableAt one_ne_zero), inner_add_left]

/-- Pointwise polarization identity for `polyharmonicGradSq k`. -/
theorem polyharmonicGradSq_polarization {u v : E → ℝ} {x : E} (k : ℕ)
    (hu : ContDiffAt ℝ k u x) (hv : ContDiffAt ℝ k v x) :
    polyharmonicGradSq k v x = polyharmonicGradSq k u x + polyharmonicGradSq k (v - u) x +
      2 * polyharmonicGradInner k (v - u) u x := by
  have hsub : ContDiffAt ℝ k (v - u) x := hv.sub hu
  have h1 : polyharmonicGradSq k v x = polyharmonicGradInner k ((v - u) + u) ((v - u) + u) x := by
    rw [polyharmonicGradInner_self, sub_add_cancel]
  rw [h1, polyharmonicGradInner_add_left k hsub hu,
    polyharmonicGradInner_comm k (v - u) ((v - u) + u), polyharmonicGradInner_add_left k hsub hu,
    polyharmonicGradInner_comm k u ((v - u) + u), polyharmonicGradInner_add_left k hsub hu,
    polyharmonicGradInner_self, polyharmonicGradInner_self, polyharmonicGradInner_comm k u (v - u)]
  ring

private lemma continuousOn_gradient_of_contDiffOn {u : E → ℝ} {U : Set E}
    (hu : ContDiffOn ℝ 1 u U) (hU : IsOpen U) : ContinuousOn (∇ u) U :=
  (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
    (hu.continuousOn_fderiv_of_isOpen hU le_rfl)

/-- Continuity of `polyharmonicGradInner k u v` on an open set `U` for `C^k` functions `u, v`. -/
theorem continuousOn_polyharmonicGradInner {u v : E → ℝ} {U : Set E} (k : ℕ)
    (hU : IsOpen U) (hu : ContDiffOn ℝ k u U) (hv : ContDiffOn ℝ k v U) :
    ContinuousOn (polyharmonicGradInner k u v) U := by
  rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
  · rw [show polyharmonicGradInner (2 * q) u v =
      fun x ↦ iteratedLaplacian q u x * iteratedLaplacian q v x from
        funext fun x ↦ polyharmonicGradInner_two_mul q u v x]
    have h0 := withTop_add_le 0 (2 * q) (2 * q) (by omega)
    exact (hu.iteratedLaplacian hU h0).continuousOn.mul
      (hv.iteratedLaplacian hU h0).continuousOn
  · rw [show polyharmonicGradInner (2 * q + 1) u v =
      fun x ↦ ⟪∇ (iteratedLaplacian q u) x, ∇ (iteratedLaplacian q v) x⟫_ℝ from
        funext fun x ↦ polyharmonicGradInner_two_mul_add_one q u v x]
    have h1 := withTop_add_le 1 (2 * q) (2 * q + 1) (by omega)
    exact (continuousOn_gradient_of_contDiffOn (hu.iteratedLaplacian hU h1) hU).inner
      (continuousOn_gradient_of_contDiffOn (hv.iteratedLaplacian hU h1) hU)

/-- Continuity of `polyharmonicGradSq k u` on an open set `U` for a `C^k` function `u`. -/
theorem continuousOn_polyharmonicGradSq {u : E → ℝ} {U : Set E} (k : ℕ)
    (hU : IsOpen U) (hu : ContDiffOn ℝ k u U) : ContinuousOn (polyharmonicGradSq k u) U := by
  rw [show polyharmonicGradSq k u = polyharmonicGradInner k u u from
    funext fun x ↦ (polyharmonicGradInner_self k u x).symm]
  exact continuousOn_polyharmonicGradInner k hU hu hu

end PolyharmonicDensity

/-! ### 2. Green's First and Second Identities on the Euclidean Unit Ball -/

section UnitBallGreen

variable {d : ℕ}

/-- Radial directional derivative `∂_r u(x) = D u(x)(x)` on `EuclideanSpace ℝ (Fin d)`.
On `Metric.sphere 0 1`, `x` is the outward unit normal, so `radialDeriv u x = ⟪∇ u x, x⟫_ℝ`. -/
def radialDeriv (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ u x x

theorem radialDeriv_def (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    radialDeriv u x = fderiv ℝ u x x := rfl

@[simp, grind =] theorem radialDeriv_apply (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : radialDeriv u x = fderiv ℝ u x x := rfl

theorem radialDeriv_eq_inner_gradient (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : radialDeriv u x = ⟪∇ u x, x⟫_ℝ :=
  (inner_gradient_left (f := u) (x := x) (y := x)).symm

theorem radialDeriv_sub {u v : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    radialDeriv (u - v) x = radialDeriv u x - radialDeriv v x := by
  simp only [radialDeriv_apply, fderiv_sub hu hv, sub_apply]

theorem radialDeriv_add {u v : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    radialDeriv (u + v) x = radialDeriv u x + radialDeriv v x := by
  simp only [radialDeriv_apply, fderiv_add hu hv, add_apply]

private lemma integrableOn_ball_of_continuousOn {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f (closedBall 0 1)) : IntegrableOn f (ball 0 1) volume :=
  (hf.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall

private lemma integrable_toSphere_of_continuous {f : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ}
    (hf : Continuous f) : Integrable f (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere := by
  have : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere) :=
    ⟨by rw [TauCeti.toSphere_volume_apply_univ]; exact ENNReal.ofReal_lt_top⟩
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma continuousOn_radialDeriv_of_contDiffOn {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hf : ContDiffOn ℝ 1 f U) (hU : IsOpen U) :
    ContinuousOn (radialDeriv f) U := by
  rw [show radialDeriv f = fun x ↦ ⟪∇ f x, x⟫_ℝ from funext (radialDeriv_eq_inner_gradient f)]
  exact (continuousOn_gradient_of_contDiffOn hf hU).inner continuousOn_id

private lemma hasLocallyFinitePerimeterOn_unitBall :
    HasLocallyFinitePerimeterOn (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (⊤ : Opens (EuclideanSpace ℝ (Fin d))) (ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  HasLocallyFinitePerimeterOn.of_perimeter_ne_top measurableSet_ball.nullMeasurableSet <| by
    rw [TauCeti.perimeter_ball zero_lt_one]
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) measure_ball_lt_top.ne

private lemma setIntegral_sphere_hausdorff_eq_toSphere (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    (∫ y in sphere (0 : EuclideanSpace ℝ (Fin d)) 1, f y ∂μHE[d - 1]) =
      ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, f ξ ∂(volume : Measure _).toSphere := by
  have hmeas : (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (sphere 0 1) =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.map
        ((↑) : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → EuclideanSpace ℝ (Fin d)) := by
    simpa only [finrank_euclideanSpace_fin] using
      (TauCeti.euclideanHausdorffMeasure_restrict_sphere (E := EuclideanSpace ℝ (Fin d)))
  rw [hmeas, (MeasurableEmbedding.subtypeVal isClosed_sphere.measurableSet).integral_map]

/-- **Green's first identity on the Euclidean unit ball** against `volume.toSphere`. -/
theorem green_first_identity_unitBall (_hd : 1 ≤ d)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hsub : closedBall 0 1 ⊆ U)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 1 v U) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) 1, ⟪∇ v x, ∇ u x⟫_ℝ =
      -(∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) 1, v x * Δ u x) +
        ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          v ξ * radialDeriv u ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere := by
  have hG := green_first_identity hasLocallyFinitePerimeterOn_unitBall isBounded_ball hU
    (closure_ball_subset_closedBall.trans hsub) hv hu
  have hlhs : ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) 1, ⟪spatialGrad v x, spatialGrad u x⟫_ℝ =
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) 1, ⟪∇ v x, ∇ u x⟫_ℝ :=
    setIntegral_congr_fun measurableSet_ball fun x _ ↦ by simp only [spatialGrad_eq_gradient]
  have hrhs : (∫ y in reducedBoundary (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ (ball 0 1),
        v y * ⟪spatialGrad u y, outerNormal volume ⊤ (ball 0 1) y⟫_ℝ ∂μHE[d - 1]) =
      ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        v ξ * radialDeriv u ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere := by
    rw [TauCeti.reducedBoundary_ball zero_lt_one,
      ← setIntegral_sphere_hausdorff_eq_toSphere (fun y ↦ v y * radialDeriv u y)]
    refine setIntegral_congr_fun isClosed_sphere.measurableSet fun y hy ↦ ?_
    rw [spatialGrad_eq_gradient, TauCeti.outerNormal_ball zero_lt_one hy,
      inv_one, sub_zero, one_smul, ← radialDeriv_eq_inner_gradient]
  rw [hlhs, hrhs] at hG; linarith

/-- **Green's second identity on the Euclidean unit ball** against `volume.toSphere`. -/
theorem green_second_identity_unitBall (hd : 1 ≤ d)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hsub : closedBall 0 1 ⊆ U)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) 1, (u x * Δ v x - Δ u x * v x) =
      ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (u ξ * radialDeriv v ξ - radialDeriv u ξ * v ξ)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere := by
  have h1 := green_first_identity_unitBall hd hU hsub hv (hu.of_le (by norm_num))
  have h2 := green_first_identity_unitBall hd hU hsub hu (hv.of_le (by norm_num))
  have hsymm : ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) 1, ⟪∇ u x, ∇ v x⟫_ℝ =
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) 1, ⟪∇ v x, ∇ u x⟫_ℝ :=
    setIntegral_congr_fun measurableSet_ball fun _ _ ↦ real_inner_comm _ _
  have hsp : ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiffOn ℝ 2 f U →
      Continuous (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ f ξ) ∧
      Continuous (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ radialDeriv f ξ) := fun hf ↦
    ⟨(hf.continuousOn.mono hsub).comp_continuous continuous_subtypeVal fun ξ ↦
        sphere_subset_closedBall ξ.property,
      ((continuousOn_radialDeriv_of_contDiffOn (hf.of_le (by norm_num)) hU).mono hsub
        ).comp_continuous continuous_subtypeVal fun ξ ↦ sphere_subset_closedBall ξ.property⟩
  have hint_uΔv : IntegrableOn (fun x ↦ u x * Δ v x) (ball 0 1) volume :=
    integrableOn_ball_of_continuousOn
      ((hu.continuousOn.mono hsub).mul ((hv.continuousOn_laplacian hU).mono hsub))
  have hint_Δuv : IntegrableOn (fun x ↦ Δ u x * v x) (ball 0 1) volume :=
    integrableOn_ball_of_continuousOn
      (((hu.continuousOn_laplacian hU).mono hsub).mul (hv.continuousOn.mono hsub))
  have hlhs_eq : ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) 1, (u x * Δ v x - Δ u x * v x) =
      (∫ x in ball 0 1, u x * Δ v x) - ∫ x in ball 0 1, v x * Δ u x := by
    rw [integral_sub hint_uΔv hint_Δuv]
    congr 1; exact setIntegral_congr_fun measurableSet_ball fun _ _ ↦ mul_comm _ _
  have hrhs_eq : (∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (u ξ * radialDeriv v ξ - radialDeriv u ξ * v ξ) ∂(volume : Measure _).toSphere) =
      (∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        u ξ * radialDeriv v ξ ∂(volume : Measure _).toSphere) -
      ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        v ξ * radialDeriv u ξ ∂(volume : Measure _).toSphere := by
    have hsp1 : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        u ξ * radialDeriv v ξ) (volume : Measure _).toSphere :=
      integrable_toSphere_of_continuous ((hsp hu).1.mul (hsp hv).2)
    have hsp2 : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        radialDeriv u ξ * v ξ) (volume : Measure _).toSphere :=
      integrable_toSphere_of_continuous ((hsp hu).2.mul (hsp hv).1)
    rw [integral_sub hsp1 hsp2]
    congr 1; exact integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)
  rw [hlhs_eq, hrhs_eq]; linarith

end UnitBallGreen

/-! ### 3. Iterated Polyharmonic Green Identity and Dirichlet Orthogonality on the Unit Ball -/

section UnitBallPolyharmonic

variable {d : ℕ}

private lemma integral_unitBall_iteratedLaplacian_shift (hd : 1 ≤ d)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hsub : closedBall 0 1 ⊆ U)
    {w u : EuclideanSpace ℝ (Fin d) → ℝ} (q r : ℕ)
    (hw : ContDiffOn ℝ (2 * q : ℕ) w U) (hu : ContDiffOn ℝ (2 * (r + q) : ℕ) u U) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) 1,
        iteratedLaplacian q w x * iteratedLaplacian r u x =
      (∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) 1, w x * iteratedLaplacian (r + q) u x) +
        ∑ j ∈ Finset.range q,
          ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            (radialDeriv (iteratedLaplacian j w) ξ * iteratedLaplacian (r + q - 1 - j) u ξ -
              iteratedLaplacian j w ξ * radialDeriv (iteratedLaplacian (r + q - 1 - j) u) ξ)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere := by
  induction q generalizing r with
  | zero => simp
  | succ q ih =>
    have hwq : ContDiffOn ℝ 2 (iteratedLaplacian q w) U :=
      hw.iteratedLaplacian hU (withTop_add_le 2 (2 * q) (2 * (q + 1)) (by omega))
    have hur : ContDiffOn ℝ 2 (iteratedLaplacian r u) U :=
      hu.iteratedLaplacian hU (withTop_add_le 2 (2 * r) (2 * (r + (q + 1))) (by omega))
    have hG2 := green_second_identity_unitBall hd hU hsub hwq hur
    have hint1 : IntegrableOn (fun x ↦ iteratedLaplacian q w x * Δ (iteratedLaplacian r u) x)
        (ball 0 1) volume := integrableOn_ball_of_continuousOn
      ((hwq.continuousOn.mono hsub).mul ((hur.continuousOn_laplacian hU).mono hsub))
    have hint2 : IntegrableOn (fun x ↦ Δ (iteratedLaplacian q w) x * iteratedLaplacian r u x)
        (ball 0 1) volume := integrableOn_ball_of_continuousOn
      (((hwq.continuousOn_laplacian hU).mono hsub).mul (hur.continuousOn.mono hsub))
    rw [integral_sub hint1 hint2] at hG2
    have hneg : (∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (radialDeriv (iteratedLaplacian q w) ξ * iteratedLaplacian r u ξ -
            iteratedLaplacian q w ξ * radialDeriv (iteratedLaplacian r u) ξ)
          ∂(volume : Measure _).toSphere) =
        -(∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (iteratedLaplacian q w ξ * radialDeriv (iteratedLaplacian r u) ξ -
            radialDeriv (iteratedLaplacian q w) ξ * iteratedLaplacian r u ξ)
          ∂(volume : Measure _).toSphere) := by
      rw [← integral_neg]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    have hstep : ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) 1,
          iteratedLaplacian (q + 1) w x * iteratedLaplacian r u x =
        (∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) 1,
          iteratedLaplacian q w x * iteratedLaplacian (r + 1) u x) +
        ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (radialDeriv (iteratedLaplacian q w) ξ * iteratedLaplacian r u ξ -
            iteratedLaplacian q w ξ * radialDeriv (iteratedLaplacian r u) ξ)
          ∂(volume : Measure _).toSphere := by simp only [iteratedLaplacian_succ] at *; linarith
    have hih := ih (r + 1) (hw.of_le (by exact_mod_cast (by omega : 2 * q ≤ 2 * (q + 1))))
      ((by omega : 2 * (r + 1 + q) = 2 * (r + (q + 1))) ▸ hu)
    rw [hstep, hih, Finset.sum_range_succ, add_assoc,
      show r + 1 + q = r + (q + 1) by omega, show r + (q + 1) - 1 - q = r by omega]

/-- **Higher-order polyharmonic Green identity on the Euclidean unit ball.** -/
theorem integral_unitBall_polyharmonicGradInner (hd : 1 ≤ d) (m : ℕ)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hsub : closedBall 0 1 ⊆ U)
    {w u : EuclideanSpace ℝ (Fin d) → ℝ} (hw : ContDiffOn ℝ (m + 1 : ℕ) w U)
    (hu : ContDiffOn ℝ (2 * m + 2 : ℕ) u U) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) 1, polyharmonicGradInner (m + 1) w u x =
      (-1 : ℝ) ^ (m + 1) *
        (∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) 1, w x * iteratedLaplacian (m + 1) u x) +
      (if Even m then
        ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          iteratedLaplacian (m / 2) w ξ * radialDeriv (iteratedLaplacian (m / 2) u) ξ
          ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere else 0) +
      (-1 : ℝ) ^ (m + 1) *
        ∑ j ∈ Finset.range ((m + 1) / 2),
          ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            (radialDeriv (iteratedLaplacian j w) ξ * iteratedLaplacian (m - j) u ξ -
              iteratedLaplacian j w ξ * radialDeriv (iteratedLaplacian (m - j) u) ξ)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere := by
  rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
  · have hsign : (-1 : ℝ) ^ (2 * q + 1) = -1 := Odd.neg_one_pow (odd_two_mul_add_one q)
    simp only [polyharmonicGradInner_two_mul_add_one, even_two_mul, ite_true,
      show 2 * q / 2 = q by omega, show (2 * q + 1) / 2 = q by omega, hsign]
    rw [green_first_identity_unitBall hd hU hsub
        (hu.iteratedLaplacian hU (withTop_add_le 2 (2 * q) (2 * (2 * q) + 2) (by omega)))
        (hw.iteratedLaplacian hU (withTop_add_le 1 (2 * q) (2 * q + 1) (by omega))),
      ← iteratedLaplacian_succ q u,
      integral_unitBall_iteratedLaplacian_shift hd hU hsub q (q + 1)
        (hw.of_le (by exact_mod_cast (by omega : 2 * q ≤ 2 * q + 1)))
        ((by omega : 2 * (q + 1 + q) = 2 * (2 * q) + 2) ▸ hu),
      show q + 1 + q = 2 * q + 1 by omega]
    simp only [Nat.add_sub_cancel]; ring
  · have hodd : ¬ Even (2 * q + 1) := by rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one q
    have hsign : (-1 : ℝ) ^ (2 * q + 1 + 1) = 1 := Even.neg_one_pow ⟨q + 1, by omega⟩
    have hm1 : 2 * q + 1 + 1 = 2 * (q + 1) := by omega
    simp only [hodd, ite_false, show (2 * q + 1 + 1) / 2 = q + 1 by omega, hsign, add_zero, one_mul]
    rw [hm1, show polyharmonicGradInner (2 * (q + 1)) w u =
      fun x ↦ iteratedLaplacian (q + 1) w x * iteratedLaplacian (q + 1) u x from
        funext fun x ↦ polyharmonicGradInner_two_mul (q + 1) w u x,
      integral_unitBall_iteratedLaplacian_shift hd hU hsub (q + 1) (q + 1)
        (hm1.symm ▸ hw) ((by omega : 2 * (q + 1 + (q + 1)) = 2 * (2 * q + 1) + 2) ▸ hu),
      show q + 1 + (q + 1) = 2 * (q + 1) by omega]
    simp only [show 2 * (q + 1) - 1 = 2 * q + 1 by omega]

/-- **Boundary energy formula for `(m + 1)`-polyharmonic functions on `Metric.ball 0 1`**. -/
theorem integral_unitBall_polyharmonicGradSq_of_polyharmonic (hd : 1 ≤ d) (m : ℕ)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hsub : closedBall 0 1 ⊆ U)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffOn ℝ (2 * m + 2 : ℕ) u U)
    (hpoly : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1, iteratedLaplacian (m + 1) u x = 0) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) 1, polyharmonicGradSq (m + 1) u x =
      (if Even m then
        ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          iteratedLaplacian (m / 2) u ξ * radialDeriv (iteratedLaplacian (m / 2) u) ξ
          ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere else 0) +
      (-1 : ℝ) ^ (m + 1) *
        ∑ j ∈ Finset.range ((m + 1) / 2),
          ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            (radialDeriv (iteratedLaplacian j u) ξ * iteratedLaplacian (m - j) u ξ -
              iteratedLaplacian j u ξ * radialDeriv (iteratedLaplacian (m - j) u) ξ)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere := by
  have hG := integral_unitBall_polyharmonicGradInner hd m hU hsub
    (hu.of_le (by exact_mod_cast (by omega : m + 1 ≤ 2 * m + 2))) hu
  have hzero : ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      u x * iteratedLaplacian (m + 1) u x = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hpoly x hx, mul_zero]
  simp_rw [polyharmonicGradInner_self] at hG
  rw [hG, hzero, mul_zero, zero_add]

/-- **Polyharmonic Dirichlet orthogonality on the Euclidean unit ball.** -/
theorem integral_unitBall_polyharmonicGradInner_eq_zero (hd : 1 ≤ d) (m : ℕ)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hsub : closedBall 0 1 ⊆ U)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiffOn ℝ (2 * m + 2 : ℕ) u U) (hv : ContDiffOn ℝ (m + 1 : ℕ) v U)
    (hpoly : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1, iteratedLaplacian (m + 1) u x = 0)
    (hD : ∀ k, 2 * k ≤ m → ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      iteratedLaplacian k v ξ = iteratedLaplacian k u ξ)
    (hN : ∀ k, 2 * k + 1 ≤ m → ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      radialDeriv (iteratedLaplacian k v) ξ = radialDeriv (iteratedLaplacian k u) ξ) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      polyharmonicGradInner (m + 1) (v - u) u x = 0 := by
  have hu1 : ContDiffOn ℝ (m + 1 : ℕ) u U :=
    hu.of_le (by exact_mod_cast (by omega : m + 1 ≤ 2 * m + 2))
  have hG := integral_unitBall_polyharmonicGradInner hd m hU hsub (w := v - u) (hv.sub hu1) hu
  have hzero : ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      (v - u) x * iteratedLaplacian (m + 1) u x = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hpoly x hx, mul_zero]
  have hwD : ∀ k, 2 * k ≤ m → ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      iteratedLaplacian k (v - u) ξ = 0 := fun k hk ξ ↦
    iteratedLaplacian_sub_eq_zero_of_eq hU hu1 hv (hsub (sphere_subset_closedBall ξ.property)) hk
      (hD k hk ξ)
  have hwN : ∀ k, 2 * k + 1 ≤ m → ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      radialDeriv (iteratedLaplacian k (v - u)) ξ = 0 := fun k hk ξ ↦ by
    have hξU := hU.mem_nhds (hsub (sphere_subset_closedBall ξ.property))
    have hle : ((2 * k : ℕ) : WithTop ℕ∞) ≤ ((m + 1 : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast (by omega : 2 * k ≤ m + 1)
    have h1 := withTop_add_le 1 (2 * k) (m + 1) (by omega)
    rw [radialDeriv_apply, (iteratedLaplacian_sub_nhds (m := k) ((hv.contDiffAt hξU).of_le hle)
        ((hu1.contDiffAt hξU).of_le hle)).fderiv_eq, ← radialDeriv_apply,
      radialDeriv_sub (((hv.contDiffAt hξU).iteratedLaplacian h1).differentiableAt one_ne_zero)
        (((hu1.contDiffAt hξU).iteratedLaplacian h1).differentiableAt one_ne_zero),
      hN k hk ξ, sub_self]
  have hmid : (if Even m then ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      iteratedLaplacian (m / 2) (v - u) ξ * radialDeriv (iteratedLaplacian (m / 2) u) ξ
      ∂(volume : Measure _).toSphere else 0) = 0 := by
    split_ifs with hm
    · exact integral_eq_zero_of_ae (Eventually.of_forall fun ξ ↦ by
        change iteratedLaplacian (m / 2) (v - u) ξ * _ = 0; rw [hwD (m / 2) (by omega) ξ, zero_mul])
    · rfl
  have hsum : ∑ j ∈ Finset.range ((m + 1) / 2), ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (radialDeriv (iteratedLaplacian j (v - u)) ξ * iteratedLaplacian (m - j) u ξ -
        iteratedLaplacian j (v - u) ξ * radialDeriv (iteratedLaplacian (m - j) u) ξ)
      ∂(volume : Measure _).toSphere = 0 := Finset.sum_eq_zero fun j hj ↦ by
    rw [Finset.mem_range] at hj
    exact integral_eq_zero_of_ae (Eventually.of_forall fun ξ ↦ by
      change radialDeriv (iteratedLaplacian j (v - u)) ξ * _ -
        iteratedLaplacian j (v - u) ξ * _ = 0
      rw [hwN j (by omega) ξ, hwD j (by omega) ξ, zero_mul, zero_mul, sub_self])
  rw [hG, hzero, hmid, hsum]; ring

/-- **Polyharmonic Pythagorean identity on the Euclidean unit ball.** -/
theorem integral_unitBall_polyharmonicGradSq_eq_add (hd : 1 ≤ d) (m : ℕ)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hsub : closedBall 0 1 ⊆ U)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiffOn ℝ (2 * m + 2 : ℕ) u U) (hv : ContDiffOn ℝ (m + 1 : ℕ) v U)
    (hpoly : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1, iteratedLaplacian (m + 1) u x = 0)
    (hD : ∀ k, 2 * k ≤ m → ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      iteratedLaplacian k v ξ = iteratedLaplacian k u ξ)
    (hN : ∀ k, 2 * k + 1 ≤ m → ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      radialDeriv (iteratedLaplacian k v) ξ = radialDeriv (iteratedLaplacian k u) ξ) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) 1, polyharmonicGradSq (m + 1) v x =
      (∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) 1, polyharmonicGradSq (m + 1) u x) +
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) 1, polyharmonicGradSq (m + 1) (v - u) x := by
  have hu1 : ContDiffOn ℝ (m + 1 : ℕ) u U :=
    hu.of_le (by exact_mod_cast (by omega : m + 1 ≤ 2 * m + 2))
  have hint_u : IntegrableOn (polyharmonicGradSq (m + 1) u) (ball 0 1) volume :=
    integrableOn_ball_of_continuousOn ((continuousOn_polyharmonicGradSq (m + 1) hU hu1).mono hsub)
  have hint_vu : IntegrableOn (polyharmonicGradSq (m + 1) (v - u)) (ball 0 1) volume :=
    integrableOn_ball_of_continuousOn
      ((continuousOn_polyharmonicGradSq (m + 1) hU (hv.sub hu1)).mono hsub)
  have hint_sum : IntegrableOn
      (fun x ↦ polyharmonicGradSq (m + 1) u x + polyharmonicGradSq (m + 1) (v - u) x)
      (ball 0 1) volume := hint_u.add hint_vu
  have hint_in : IntegrableOn (fun x ↦ 2 * polyharmonicGradInner (m + 1) (v - u) u x)
      (ball 0 1) volume := (integrableOn_ball_of_continuousOn
      ((continuousOn_polyharmonicGradInner (m + 1) hU (hv.sub hu1) hu1).mono hsub)).const_mul 2
  have hpt : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      polyharmonicGradSq (m + 1) v x =
        (polyharmonicGradSq (m + 1) u x + polyharmonicGradSq (m + 1) (v - u) x) +
          2 * polyharmonicGradInner (m + 1) (v - u) u x := fun x hx ↦
    polyharmonicGradSq_polarization (m + 1)
      (hu1.contDiffAt (hU.mem_nhds (hsub (ball_subset_closedBall hx))))
      (hv.contDiffAt (hU.mem_nhds (hsub (ball_subset_closedBall hx))))
  rw [setIntegral_congr_fun measurableSet_ball hpt,
    integral_add hint_sum hint_in, integral_add hint_u hint_vu, integral_const_mul,
    integral_unitBall_polyharmonicGradInner_eq_zero hd m hU hsub hu hv hpoly hD hN,
    mul_zero, add_zero]

/-- **Variational minimality of polyharmonic extensions on the Euclidean unit ball.** -/
theorem integral_unitBall_polyharmonicGradSq_ge (hd : 1 ≤ d) (m : ℕ)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hsub : closedBall 0 1 ⊆ U)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiffOn ℝ (2 * m + 2 : ℕ) u U) (hv : ContDiffOn ℝ (m + 1 : ℕ) v U)
    (hpoly : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1, iteratedLaplacian (m + 1) u x = 0)
    (hD : ∀ k, 2 * k ≤ m → ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      iteratedLaplacian k v ξ = iteratedLaplacian k u ξ)
    (hN : ∀ k, 2 * k + 1 ≤ m → ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      radialDeriv (iteratedLaplacian k v) ξ = radialDeriv (iteratedLaplacian k u) ξ) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) 1, polyharmonicGradSq (m + 1) u x ≤
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) 1, polyharmonicGradSq (m + 1) v x := by
  rw [integral_unitBall_polyharmonicGradSq_eq_add hd m hU hsub hu hv hpoly hD hN]
  linarith [setIntegral_nonneg (μ := volume) (s := ball (0 : EuclideanSpace ℝ (Fin d)) 1)
    measurableSet_ball fun x _ ↦ polyharmonicGradSq_nonneg (m + 1) (v - u) x]

private lemma eq_const_on_closedBall_of_ball (hd : 1 ≤ d) {w : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : ℝ} (hw : ContinuousOn w (closedBall 0 1)) (hball : ∀ x ∈ ball 0 1, w x = c) :
    ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, w x = c := fun x hx ↦ by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  rw [← closure_ball (0 : EuclideanSpace ℝ (Fin d)) one_ne_zero] at hx
  exact (closure_minimal (t := closedBall 0 1 ∩ w ⁻¹' {c})
    (fun y hy ↦ ⟨ball_subset_closedBall hy, hball y hy⟩)
    (hw.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton) hx).2

private lemma eq_zero_on_closedBall_of_gradient_eq_zero (hd : 1 ≤ d)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hsub : closedBall 0 1 ⊆ U)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : ContDiffOn ℝ 1 w U)
    (hgrad : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1, ∇ w x = 0)
    (hbdy : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, w ξ = 0) :
    ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, w x = 0 := by
  have hconst_cl := eq_const_on_closedBall_of_ball hd (hw.continuousOn.mono hsub) fun x hx ↦
    (convex_ball (0 : EuclideanSpace ℝ (Fin d)) 1).is_const_of_fderivWithin_eq_zero
      ((hw.differentiableOn one_ne_zero).mono (ball_subset_closedBall.trans hsub))
      (fun y hy ↦ by
        rw [fderivWithin_of_isOpen isOpen_ball hy]
        exact (TauCeti.gradient_eq_zero_iff (f := w) (x := y)).mp (hgrad y hy))
      hx (mem_ball_self zero_lt_one)
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.basisFun (Fin d) ℝ ⟨0, by omega⟩
  have he : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin d) ℝ).norm_eq_one ⟨0, by omega⟩
  have hw0 : w 0 = 0 := by
    have h1 := hconst_cl e (sphere_subset_closedBall (by simp [he]))
    rw [hbdy ⟨e, by simp [he]⟩] at h1; exact h1.symm
  exact fun x hx ↦ (hconst_cl x hx).trans hw0

private lemma eq_zero_on_ball_of_integral_nonneg_eq_zero {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_cont : ContinuousOn g (ball 0 1)) (hg_nn : ∀ x ∈ ball 0 1, 0 ≤ g x)
    (hg_int : IntegrableOn g (ball 0 1) volume) (hzero : ∫ x in ball 0 1, g x = 0) :
    ∀ x ∈ ball 0 1, g x = 0 := fun x hx ↦ by
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_ball).mpr (Eventually.of_forall hg_nn)) hg_int).mp hzero
  by_contra hne
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp <| Filter.inter_mem
    ((hg_cont.continuousAt (isOpen_ball.mem_nhds hx)).preimage_mem_nhds
      (Ioi_mem_nhds (lt_of_le_of_ne (hg_nn x hx) (Ne.symm hne)))) (isOpen_ball.mem_nhds hx)
  exact (measure_ball_pos volume x hr).ne' <| measure_mono_null
    (t := {y | g y ≠ 0} ∩ ball (0 : EuclideanSpace ℝ (Fin d)) 1)
    (fun y hy ↦ ⟨(hball hy).1.ne', (hball hy).2⟩)
    (by rw [← Measure.restrict_apply' measurableSet_ball]; exact ae_iff.mp hae)

private lemma eq_zero_on_closedBall_of_iteratedLaplacian_eq_zero (hd : 1 ≤ d)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hsub : closedBall 0 1 ⊆ U)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (q : ℕ) (hw : ContDiffOn ℝ (2 * q : ℕ) w U)
    (hLq : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1, iteratedLaplacian q w x = 0)
    (hD : ∀ j < q, ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, iteratedLaplacian j w ξ = 0) :
    ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, w x = 0 := by
  induction q generalizing w with
  | zero => exact eq_const_on_closedBall_of_ball hd (hw.continuousOn.mono hsub) hLq
  | succ q ih =>
    have hwq : ContDiffOn ℝ 2 (iteratedLaplacian q w) U :=
      hw.iteratedLaplacian hU (withTop_add_le 2 (2 * q) (2 * (q + 1)) (by omega))
    have hG1 := green_first_identity_unitBall hd hU hsub hwq (hwq.of_le (by norm_num))
    have hLap : ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) 1,
        iteratedLaplacian q w x * Δ (iteratedLaplacian q w) x = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        rw [← iteratedLaplacian_succ, hLq x hx, mul_zero]
    have hBdy : ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        iteratedLaplacian q w ξ * radialDeriv (iteratedLaplacian q w) ξ
        ∂(volume : Measure _).toSphere = 0 :=
      integral_eq_zero_of_ae (Eventually.of_forall fun ξ ↦ by
        change iteratedLaplacian q w ξ * _ = 0; rw [hD q (Nat.lt_succ_self q) ξ, zero_mul])
    have hgrad_sq : ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) 1,
        ‖∇ (iteratedLaplacian q w) x‖ ^ 2 = 0 := by
      rw [setIntegral_congr_fun measurableSet_ball fun _ _ ↦ (real_inner_self_eq_norm_sq _).symm,
        hG1, hLap, hBdy]; ring
    have hgc : ContinuousOn (fun x ↦ ‖∇ (iteratedLaplacian q w) x‖ ^ 2) (closedBall 0 1) :=
      ((continuousOn_gradient_of_contDiffOn (hwq.of_le (by norm_num)) hU).mono hsub).norm.pow 2
    have hLq_zero := eq_zero_on_closedBall_of_gradient_eq_zero hd hsub (hwq.of_le (by norm_num))
      (fun x hx ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp (eq_zero_on_ball_of_integral_nonneg_eq_zero
        (hgc.mono ball_subset_closedBall) (fun _ _ ↦ sq_nonneg _)
        (integrableOn_ball_of_continuousOn hgc) hgrad_sq x hx))) (hD q (Nat.lt_succ_self q))
    exact ih (hw.of_le (by exact_mod_cast (by omega : 2 * q ≤ 2 * (q + 1))))
      (fun x hx ↦ hLq_zero x (ball_subset_closedBall hx)) (fun j hj ↦ hD j (Nat.lt_succ_of_lt hj))

/-- **Sharp equality characterization for polyharmonic variational minimality on `ball 0 1`**:
equality `∫_{B_1} |∇^{m + 1} v|^2 = ∫_{B_1} |∇^{m + 1} u|^2` holds if and only if `v` and `u`
coincide on `Metric.closedBall 0 1`. Requires only `v ∈ C^{m + 1}(U)`. -/
theorem integral_unitBall_polyharmonicGradSq_eq_iff (hd : 1 ≤ d) (m : ℕ)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hsub : closedBall 0 1 ⊆ U)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiffOn ℝ (2 * m + 2 : ℕ) u U) (hv : ContDiffOn ℝ (m + 1 : ℕ) v U)
    (hpoly : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1, iteratedLaplacian (m + 1) u x = 0)
    (hD : ∀ k, 2 * k ≤ m → ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      iteratedLaplacian k v ξ = iteratedLaplacian k u ξ)
    (hN : ∀ k, 2 * k + 1 ≤ m → ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      radialDeriv (iteratedLaplacian k v) ξ = radialDeriv (iteratedLaplacian k u) ξ) :
    (∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) 1, polyharmonicGradSq (m + 1) v x =
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) 1, polyharmonicGradSq (m + 1) u x) ↔
      EqOn v u (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  have hu1 : ContDiffOn ℝ (m + 1 : ℕ) u U :=
    hu.of_le (by exact_mod_cast (by omega : m + 1 ≤ 2 * m + 2))
  have hvu : ContDiffOn ℝ (m + 1 : ℕ) (v - u) U := hv.sub hu1
  refine ⟨fun heq ↦ ?_, fun heqOn ↦ setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_⟩
  · have hpyth := integral_unitBall_polyharmonicGradSq_eq_add hd m hU hsub hu hv hpoly hD hN
    have hcont : ContinuousOn (polyharmonicGradSq (m + 1) (v - u)) (closedBall 0 1) :=
      (continuousOn_polyharmonicGradSq (m + 1) hU hvu).mono hsub
    have hpt := eq_zero_on_ball_of_integral_nonneg_eq_zero (hcont.mono ball_subset_closedBall)
      (fun x _ ↦ polyharmonicGradSq_nonneg (m + 1) (v - u) x)
      (integrableOn_ball_of_continuousOn hcont) (by linarith)
    have hwD : ∀ k, 2 * k ≤ m → ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        iteratedLaplacian k (v - u) ξ = 0 := fun k hk ξ ↦
      iteratedLaplacian_sub_eq_zero_of_eq hU hu1 hv (hsub (sphere_subset_closedBall ξ.property)) hk
        (hD k hk ξ)
    have hw0 : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, (v - u) x = 0 := by
      rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
      · have hLq := eq_zero_on_closedBall_of_gradient_eq_zero hd hsub
          (hvu.iteratedLaplacian hU (withTop_add_le 1 (2 * q) (2 * q + 1) (by omega)))
          (fun x hx ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp <| by
            simpa only [polyharmonicGradSq_two_mul_add_one] using hpt x hx)) (hwD q (by omega))
        exact eq_zero_on_closedBall_of_iteratedLaplacian_eq_zero hd hU hsub q
          (hvu.of_le (by exact_mod_cast (by omega : 2 * q ≤ 2 * q + 1)))
          (fun x hx ↦ hLq x (ball_subset_closedBall hx)) (fun j hj ↦ hwD j (by omega))
      · have hm1 : 2 * q + 1 + 1 = 2 * (q + 1) := by omega
        exact eq_zero_on_closedBall_of_iteratedLaplacian_eq_zero hd hU hsub (q + 1) (hm1 ▸ hvu)
          (fun x hx ↦ sq_eq_zero_iff.mp <| by
            have h := hpt x hx; rwa [hm1, polyharmonicGradSq_two_mul] at h)
          (fun j hj ↦ hwD j (by omega))
    exact fun x hx ↦ sub_eq_zero.mp (hw0 x hx)
  · have hnhds : v =ᶠ[𝓝 x] u := Filter.eventually_of_mem (isOpen_ball.mem_nhds hx)
      fun y hy ↦ heqOn (ball_subset_closedBall hy)
    rcases Nat.even_or_odd' (m + 1) with ⟨q, hq | hq⟩
    · rw [hq, polyharmonicGradSq_two_mul, polyharmonicGradSq_two_mul,
        (iteratedLaplacian_congr_nhds q hnhds).self_of_nhds]
    · rw [hq, polyharmonicGradSq_two_mul_add_one, polyharmonicGradSq_two_mul_add_one]
      simp only [gradient, (iteratedLaplacian_congr_nhds q hnhds).fderiv_eq]

end UnitBallPolyharmonic

/-! ### 4. Euler's Homogeneous Function Theorem and Radial–Harmonic Laplacian Formulas -/

section RadialHarmonic

/-- **Euler's homogeneous function theorem** (pointwise ray form): if `P : E → ℝ` is differentiable
at `x` and positively homogeneous of degree `l : ℕ` along the ray through `x`, then
`fderiv ℝ P x x = l * P x`. -/
theorem fderiv_apply_self_of_homogeneous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : E → ℝ} {x : E} {l : ℕ} (hP : DifferentiableAt ℝ P x)
    (hhom : ∀ t : ℝ, 0 < t → P (t • x) = t ^ l * P x) :
    fderiv ℝ P x x = (l : ℝ) * P x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ P (t • x)) (fderiv ℝ P x x) 1 :=
    (show HasFDerivAt P (fderiv ℝ P x) ((1 : ℝ) • x) by
        simpa only [one_smul] using hP.hasFDerivAt).comp_hasDerivAt (1 : ℝ)
      (by simpa only [one_smul] using (hasDerivAt_id' (1 : ℝ)).smul_const x)
  have h2 : HasDerivAt (fun t : ℝ ↦ P (t • x)) ((l : ℝ) * P x) 1 :=
    (show HasDerivAt (fun t : ℝ ↦ t ^ l * P x) ((l : ℝ) * P x) 1 by
        simpa only [one_pow, mul_one] using (hasDerivAt_pow l (1 : ℝ)).mul_const (P x)
      ).congr_of_eventuallyEq <|
      Filter.eventually_of_mem (Ioi_mem_nhds zero_lt_one) fun t ht ↦ hhom t ht
  exact h1.unique h2

/-- **Euler's homogeneous function theorem** for `radialDeriv` on `EuclideanSpace ℝ (Fin d)`. -/
theorem radialDeriv_of_homogeneous {d l : ℕ} {P : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hP : DifferentiableAt ℝ P x)
    (hhom : ∀ t : ℝ, 0 < t → P (t • x) = t ^ l * P x) :
    radialDeriv P x = (l : ℝ) * P x :=
  fderiv_apply_self_of_homogeneous hP hhom

/-- Gradient of a radial function `y ↦ q (‖y‖ ^ 2)` at `x`:
`∇ (fun y ↦ q (‖y‖ ^ 2)) x = (2 * deriv q (‖x‖ ^ 2)) • x`. -/
theorem gradient_comp_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {q : ℝ → ℝ} {x : E} (hq : DifferentiableAt ℝ q (‖x‖ ^ 2)) :
    ∇ (fun y : E ↦ q (‖y‖ ^ 2)) x = (2 * deriv q (‖x‖ ^ 2)) • x := by
  have hfd : HasFDerivAt (fun y : E ↦ q (‖y‖ ^ 2)) (deriv q (‖x‖ ^ 2) • (2 • innerSL ℝ x)) x :=
    hq.hasDerivAt.comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradient_left, hfd.fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, inner_smul_left, conj_trivial]
  ring

/-- Companion radial-derivative formula for a radial-times-homogeneous product
`y ↦ q (‖y‖ ^ 2) * P y` on `EuclideanSpace ℝ (Fin d)`. -/
theorem radialDeriv_radial_mul_of_homogeneous {d l : ℕ} {q : ℝ → ℝ}
    {P : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hq : DifferentiableAt ℝ q (‖x‖ ^ 2)) (hP : DifferentiableAt ℝ P x)
    (hhom : ∀ t : ℝ, 0 < t → P (t • x) = t ^ l * P x) :
    radialDeriv (fun y ↦ q (‖y‖ ^ 2) * P y) x =
      (2 * ‖x‖ ^ 2 * deriv q (‖x‖ ^ 2) + (l : ℝ) * q (‖x‖ ^ 2)) * P x := by
  have hqrad : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ q (‖y‖ ^ 2))
      (deriv q (‖x‖ ^ 2) • (2 • innerSL ℝ x)) x :=
    hq.hasDerivAt.comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  rw [radialDeriv_apply, fderiv_fun_mul hqrad.differentiableAt hP, add_apply, smul_apply,
    smul_apply, hqrad.fderiv, fderiv_apply_self_of_homogeneous hP hhom]
  simp only [smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul]
  ring

/-- General Laplacian of a radial-times-homogeneous product `y ↦ q (‖y‖ ^ 2) * P y` on `ℝ^d`. -/
theorem laplacian_radial_mul_of_homogeneous {d l : ℕ} {q : ℝ → ℝ}
    {P : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hq : ContDiffAt ℝ 2 q (‖x‖ ^ 2)) (hP : ContDiffAt ℝ 2 P x)
    (hhom : ∀ t : ℝ, 0 < t → P (t • x) = t ^ l * P x) :
    Δ (fun y ↦ q (‖y‖ ^ 2) * P y) x =
      q (‖x‖ ^ 2) * Δ P x +
        (4 * ‖x‖ ^ 2 * deriv (deriv q) (‖x‖ ^ 2) +
          2 * ((d : ℝ) + 2 * (l : ℝ)) * deriv q (‖x‖ ^ 2)) * P x := by
  have hqrad : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ q (‖y‖ ^ 2)) x :=
    hq.comp x (contDiff_norm_sq ℝ).contDiffAt
  rw [hqrad.laplacian_fun_mul hP, hq.laplacian_comp_norm_sq, finrank_euclideanSpace_fin,
    gradient_comp_norm_sq (hq.differentiableAt (by norm_num)), inner_smul_left, conj_trivial,
    real_inner_comm, inner_gradient_left,
    fderiv_apply_self_of_homogeneous (hP.differentiableAt (by norm_num)) hhom]
  ring

/-- **Radial-times-harmonic Laplacian identity** on `EuclideanSpace ℝ (Fin d)`: for `q : ℝ → ℝ`
of class `C²` at `‖x‖ ^ 2` and `P : EuclideanSpace ℝ (Fin d) → ℝ` of class `C²` at `x`, positively
homogeneous of degree `l` along the ray through `x`, and harmonic at `x` (`Δ P x = 0`),
`Δ (fun y ↦ q (‖y‖ ^ 2) * P y) x = (4 ‖x‖² q''(‖x‖²) + 2 (d + 2 l) q'(‖x‖²)) P(x)`. -/
theorem laplacian_radial_mul_harmonic {d l : ℕ} {q : ℝ → ℝ}
    {P : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hq : ContDiffAt ℝ 2 q (‖x‖ ^ 2)) (hP : ContDiffAt ℝ 2 P x)
    (hhom : ∀ t : ℝ, 0 < t → P (t • x) = t ^ l * P x) (hΔP : Δ P x = 0) :
    Δ (fun y ↦ q (‖y‖ ^ 2) * P y) x =
      (4 * ‖x‖ ^ 2 * deriv (deriv q) (‖x‖ ^ 2) +
        2 * ((d : ℝ) + 2 * (l : ℝ)) * deriv q (‖x‖ ^ 2)) * P x := by
  rw [laplacian_radial_mul_of_homogeneous hq hP hhom, hΔP, mul_zero, zero_add]

end RadialHarmonic

/-! ### 5. Non-Vacuity Witnesses -/

section Witnesses

/-- On `EuclideanSpace ℝ (Fin d)`, `u(x) = 1 + c * (1 - ‖x‖^2)` has constant Laplacian `-2 * c * d`
and is biharmonic (`iteratedLaplacian 2 u = 0`). -/
theorem iteratedLaplacian_two_affine_one_sub_norm_sq (d : ℕ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    iteratedLaplacian 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ 1 + c * (1 - ‖y‖ ^ 2)) x = 0 := by
  let q : ℝ → ℝ := fun t ↦ 1 + c * (1 - t)
  have hq : ContDiff ℝ 2 q :=
    contDiff_const.add (contDiff_const.mul (contDiff_const.sub contDiff_id))
  have hq1 : deriv q = fun _ ↦ -c := funext fun t ↦
    (by simpa only [zero_sub, mul_neg, mul_one] using
      (((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).const_mul c).const_add (1 : ℝ) :
      HasDerivAt q (-c) t).deriv
  have hΔ : Δ (fun y : EuclideanSpace ℝ (Fin d) ↦ q (‖y‖ ^ 2)) = fun _ ↦ -(2 * c * (d : ℝ)) :=
    funext fun y ↦ by
      rw [hq.contDiffAt.laplacian_comp_norm_sq, hq1, deriv_const', finrank_euclideanSpace_fin]
      ring
  change iteratedLaplacian 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ q (‖y‖ ^ 2)) x = 0
  rw [iteratedLaplacian_succ, iteratedLaplacian_one, hΔ]
  exact congrFun (laplacian_const (c := -(2 * c * (d : ℝ)))) x

/-- Exact second-order polyharmonic energy of `u(x) = 1 - ‖x‖^2` on `Metric.ball 0 1 ⊆ ℝ^d`. -/
theorem integral_unitBall_polyharmonicGradSq_two_one_sub_norm_sq (d : ℕ) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) 1,
        polyharmonicGradSq 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ 1 - ‖y‖ ^ 2) x =
      4 * (d : ℝ) ^ 2 * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ 1 - ‖y‖ ^ 2
  have hsq : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      polyharmonicGradSq 2 f x = 4 * (d : ℝ) ^ 2 := fun x _ ↦ by
    have hΔ : Δ f x = -2 * (d : ℝ) := by
      rw [show f = (fun _ ↦ (1 : ℝ)) - fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2 from rfl,
        (contDiffAt_const (c := (1 : ℝ))).laplacian_sub (contDiff_norm_sq ℝ).contDiffAt,
        laplacian_const, TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin]
      simp only [Pi.zero_apply, zero_sub]; ring
    rw [show polyharmonicGradSq 2 f x = (iteratedLaplacian 1 f x) ^ 2 from
      polyharmonicGradSq_two_mul 1 f x, iteratedLaplacian_one, hΔ]; ring
  change ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) 1, polyharmonicGradSq 2 f x = _
  rw [setIntegral_congr_fun measurableSet_ball hsq, setIntegral_const, smul_eq_mul, mul_comm]

/-- Witness for `laplacian_radial_mul_harmonic`: `Δ (fun y ↦ ‖y‖ ^ 2 * y 0) x = 8 * x 0`. -/
theorem laplacian_norm_sq_mul_coord (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 * y 0) x = 8 * x 0 := by
  let P : EuclideanSpace ℝ (Fin 2) → ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  have hΔP : Δ P x = 0 := by
    rw [TauCeti.laplacian_eq_traceL, show fderiv ℝ P = fun _ ↦ EuclideanSpace.proj (𝕜 := ℝ) 0 from
      funext fun _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).fderiv, fderiv_fun_const]; simp
  have h := laplacian_radial_mul_harmonic (d := 2) (l := 1) (q := id) (P := P) (x := x)
    contDiffAt_id (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt
    (fun t _ ↦ by simp [P]) hΔP
  simpa [P, deriv_id'', show (2 : ℝ) * (2 + 2) = 8 by norm_num] using h

/-- Witness for `radialDeriv_radial_mul_of_homogeneous`:
`radialDeriv (fun y ↦ ‖y‖ ^ 2 * y 0) x = 3 * ‖x‖ ^ 2 * x 0`. -/
theorem radialDeriv_norm_sq_mul_coord (x : EuclideanSpace ℝ (Fin 2)) :
    radialDeriv (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 * y 0) x = 3 * ‖x‖ ^ 2 * x 0 := by
  let P : EuclideanSpace ℝ (Fin 2) → ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  have h := radialDeriv_radial_mul_of_homogeneous (d := 2) (l := 1) (q := id) (P := P) (x := x)
    differentiableAt_id (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt
    (fun t _ ↦ by simp [P])
  have h' : radialDeriv (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 * y 0) x =
      (2 * ‖x‖ ^ 2 * 1 + (1 : ℝ) * ‖x‖ ^ 2) * x 0 := by simpa [P, deriv_id''] using h
  rw [h']; ring

/-- Negative witness on `ℝ^2`: `u(x) = (x 0)^4` has `iteratedLaplacian 2 u x = 24 ≠ 0`. -/
theorem not_iteratedLaplacian_two_norm_pow_four :
    (∀ x : EuclideanSpace ℝ (Fin 2),
        iteratedLaplacian 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ 4) x = 24) ∧
      iteratedLaplacian 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ 4) 0 ≠ 0 := by
  have h24 : ∀ x : EuclideanSpace ℝ (Fin 2),
      iteratedLaplacian 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ 4) x = 24 := fun x ↦ by
    rw [iteratedLaplacian_succ, iteratedLaplacian_one, ← biharmonic_apply]
    exact not_isBiharmonicOn_coord_fourth.1 x
  exact ⟨h24, by rw [h24 0]; norm_num⟩

end Witnesses

end TauCeti.PDE
