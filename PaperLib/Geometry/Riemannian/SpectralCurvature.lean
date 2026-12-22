/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Geometry.Manifold.Algebra.Monoid
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Bounds
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Family
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.OperatorTrace
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.RicciBounds
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Trace

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.ContMDiff.Log
import TauCeti.Geometry.Manifold.ContMDiff.RPow
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary.Chart
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Weak
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Conformal.Basic

/-!
# Spectral Curvature Operators, Least Ricci Curvature, and Conformal Energy Identities

Under standard Lean axioms, foundational infrastructure on smooth Riemannian manifolds for
pointwise least Ricci
curvature, weighted spectral curvature operators, gradient and Laplace–Beltrami chain rules for
powers, inverses, and exponentials, conformal scalar curvature and Yamabe energy identities, and an
integrating-factor ODE monotonicity lemma.

## Main declarations

### Least Ricci curvature (`TauCeti.Manifold`)
- `leastRicci`, `leastRicci_def`, `leastRicci_bddBelow`: pointwise minimum of `Ric_x(v, v)` over
  the unit sphere in `TangentSpace I x`.
- `leastRicci_le`, `le_leastRicci_of_forall_unit`, `le_leastRicci_iff`: unit-vector bounds and
  characterization.
- `leastRicci_mul_norm_sq_le`: `leastRicci * ‖v‖^2 ≤ Ric(v, v)` for every tangent vector `v`.
- `exists_unit_ricciTensor_eq_leastRicci`: attainment on the unit sphere when `1 ≤ finrank ℝ E`.
- `leastRicci_eq_of_einstein`, `leastRicci_sphere`: Einstein evaluation and round sphere formula.

### Spectral curvature operators (`TauCeti.Manifold`)
- `spectralScalarCurvature`, `spectralScalarCurvature_def`: `-γ u⁻¹ Δu + (1/2) Scal`.
- `spectralRicciCurvature`, `spectralRicciCurvature_def`: `-γ u⁻¹ Δu + leastRicci`.
- `spectralScalarCurvature_const`, `spectralRicciCurvature_const`,
  `spectralScalarCurvature_zero_weight`, `spectralRicciCurvature_zero_weight`,
  `spectralScalarCurvature_smul`, `spectralRicciCurvature_smul`,
  `spectralRicciCurvature_le_ricciTensor`, `mul_spectralRicciCurvature_le_of_pos`.

### Gradient and Laplace–Beltrami chain rules (`TauCeti.Manifold`)
- `mgradient_rpow_const`, `mgradient_exp` (complementing `TauCeti.Manifold.mgradient_log` and
  `TauCeti.Manifold.mgradient_inv` in `PaperLib.Geometry.Riemannian.WarpedLaplacian`).
- `laplaceBeltrami_rpow`, `laplaceBeltrami_exp` (complementing
  `TauCeti.Manifold.laplaceBeltrami_inv`).
- `laplaceBeltrami_div_eq_laplaceBeltrami_log_add_norm_sq`,
  `laplaceBeltrami_div_eq_divergence_inv_smul_add_norm_sq`.
- `spectralScalarCurvature_rpow_half_sub_two`: conformal Laplacian power identity for
  `v = u ^ ((n - 2) / 2)`.

### Conformal scalar curvature and Yamabe energy (`Bundle.ContMDiffRiemannianMetric`)
- `scalarCurvature_rescale_sq`: scalar curvature of `u^2 g`.
- `spectralScalarCurvature_sub_eq_half_mul_sq_rescale_sq`,
  `spectralScalarCurvature_ge_iff_scalarCurvature_rescale_sq_nonneg`,
  `spectralScalarCurvature_gt_iff_scalarCurvature_rescale_sq_pos`,
  `spectralScalarCurvature_eq_iff_scalarCurvature_rescale_sq_eq_zero`: exact pointwise equivalence
  between weighted spectral scalar curvature and scalar curvature of `u^2 g`.
- `scalarCurvature_rescale_eq_conformalLaplacian`: pointwise Yamabe equation for `f g` with
  `φ = f ^ ((d - 2) / 4)`.
- `conformalEnergy`, `conformalEnergy_def`, `conformalEnergy_zero`, `conformalEnergy_smul`:
  Yamabe conformal energy functional on compact manifolds.
- `integral_conformalEnergy_eq_integral_scalarCurvature_rescale`,
  `conformalEnergy_eq_integral_scalarCurvature_rescale`,
  `conformalEnergy_eq_const_mul_of_const_scalarCurvature`: integrated (under standard Lean axioms)
  Yamabe energy
  identities on closed boundaryless manifolds.
- `const_scalarCurvature_pos_iff_conformalEnergy_pos`,
  `const_scalarCurvature_eq_zero_iff_conformalEnergy_eq_zero`,
  `const_scalarCurvature_nonpos_iff_conformalEnergy_nonpos`,
  `const_scalarCurvature_pos_of_conformalEnergy_pos`,
  `conformalEnergy_nonpos_of_const_scalarCurvature_nonpos`.

### Integrating-factor ODE monotonicity (`TauCeti.Manifold`)
- `hasDerivAt_exp_integral_mul`: derivative of `t ↦ exp(∫_{t₀}^t Ψ) * f(t)`.
- `antitoneOn_exp_integral_mul`: monotonicity on a convex interval.
- `nonpos_right_and_nonneg_left_of_deriv_add_mul_le`: sign comparison across `f t₀ = 0`.

### Concrete `[Nontrivial]` witnesses (`TauCeti.Manifold`)
- `leastRicci_sphere_two`, `leastRicci_sphere_four`, `ode_monotonicity_witness_linear`.
-/

public section

open Bundle MeasureTheory Metric Set
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### 1. Least Ricci curvature -/

section LeastRicci

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The **least Ricci curvature** at `x : M`: the infimum of `v ↦ Ric_x(v, v)` over the unit
sphere in `TangentSpace I x`. -/
def leastRicci (x : M) : ℝ :=
  sInf ((fun v : TangentSpace I x ↦
    (CovariantDerivative.leviCivitaConnection I M).ricciTensor x v v) ''
    Metric.sphere (0 : TangentSpace I x) 1)

/-- Definitional unfolding lemma for `TauCeti.Manifold.leastRicci`. -/
theorem leastRicci_def (x : M) :
    leastRicci I M x =
      sInf ((fun v : TangentSpace I x ↦
        (CovariantDerivative.leviCivitaConnection I M).ricciTensor x v v) ''
        Metric.sphere (0 : TangentSpace I x) 1) := by
  rw [leastRicci]

private theorem continuous_ricciQuad (x : M) :
    Continuous (fun v : TangentSpace I x ↦
      (CovariantDerivative.leviCivitaConnection I M).ricciTensor x v v) := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hEq : (fun v : TangentSpace I x ↦
      (CovariantDerivative.leviCivitaConnection I M).ricciTensor x v v) =
      fun v ↦ ∑ i, ∑ j, inner ℝ (b i) v * inner ℝ (b j) v *
        (CovariantDerivative.leviCivitaConnection I M).ricciTensor x (b j) (b i) := by
    funext v
    conv_lhs => rw [← b.sum_repr' v]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum, mul_assoc]
  rw [hEq]
  fun_prop

omit [T2Space M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem nonempty_sphere_tangentSpace (hdim : 1 ≤ Module.finrank ℝ E) (x : M) :
    (Metric.sphere (0 : TangentSpace I x) 1).Nonempty := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hpos : 0 < Module.finrank ℝ (TangentSpace I x) := by
    rw [TauCeti.finrank_tangentSpace]
    exact hdim
  refine ⟨b ⟨0, hpos⟩, ?_⟩
  simp [b.orthonormal.1]

/-- The image of the unit tangent sphere under the Ricci quadratic form is bounded below. -/
theorem leastRicci_bddBelow (x : M) :
    BddBelow ((fun v : TangentSpace I x ↦
      (CovariantDerivative.leviCivitaConnection I M).ricciTensor x v v) ''
      Metric.sphere (0 : TangentSpace I x) 1) :=
  ((isCompact_sphere (0 : TangentSpace I x) 1).image (continuous_ricciQuad I M x)).bddBelow

/-- For every unit tangent vector `v`, `leastRicci I M x ≤ Ric_x(v, v)`. -/
theorem leastRicci_le (x : M) {v : TangentSpace I x} (hv : ‖v‖ = 1) :
    leastRicci I M x ≤ (CovariantDerivative.leviCivitaConnection I M).ricciTensor x v v := by
  rw [leastRicci_def]
  exact csInf_le (leastRicci_bddBelow I M x) ⟨v, by simpa [Metric.mem_sphere] using hv, rfl⟩

/-- If `c ≤ Ric_x(v, v)` for every unit tangent vector `v` and `1 ≤ dim E`, then
`c ≤ leastRicci I M x`. -/
theorem le_leastRicci_of_forall_unit (hdim : 1 ≤ Module.finrank ℝ E) (x : M) {c : ℝ}
    (hc : ∀ v : TangentSpace I x, ‖v‖ = 1 →
      c ≤ (CovariantDerivative.leviCivitaConnection I M).ricciTensor x v v) :
    c ≤ leastRicci I M x := by
  rw [leastRicci_def]
  refine le_csInf ((nonempty_sphere_tangentSpace I M hdim x).image _) ?_
  rintro _ ⟨v, hv, rfl⟩
  exact hc v (by simpa [Metric.mem_sphere] using hv)

/-- Characterization of lower bounds on `leastRicci` in dimension at least `1`. -/
theorem le_leastRicci_iff (hdim : 1 ≤ Module.finrank ℝ E) (x : M) (c : ℝ) :
    c ≤ leastRicci I M x ↔ ∀ v : TangentSpace I x, ‖v‖ = 1 →
      c ≤ (CovariantDerivative.leviCivitaConnection I M).ricciTensor x v v :=
  ⟨fun h v hv ↦ h.trans (leastRicci_le I M x (v := v) hv), le_leastRicci_of_forall_unit I M hdim x⟩

/-- For every tangent vector `v` (zero or nonzero, in any dimension),
`leastRicci I M x * ‖v‖^2 ≤ Ric_x(v, v)`. -/
theorem leastRicci_mul_norm_sq_le (x : M) (v : TangentSpace I x) :
    leastRicci I M x * ‖v‖ ^ 2 ≤
      (CovariantDerivative.leviCivitaConnection I M).ricciTensor x v v := by
  by_cases hv : v = 0
  · subst hv; simp
  · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u : TangentSpace I x := ‖v‖⁻¹ • v
    have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hpos.ne']
    have hle := leastRicci_le I M x hu
    have hric : (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u u =
        (‖v‖ ^ 2)⁻¹ * (CovariantDerivative.leviCivitaConnection I M).ricciTensor x v v := by
      simp only [u, map_smul, LinearMap.smul_apply, smul_eq_mul]
      field_simp [hpos.ne']
    rw [hric] at hle
    have hsq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hpos
    have hmul := mul_le_mul_of_nonneg_right hle hsq.le
    rwa [mul_right_comm, inv_mul_cancel₀ hsq.ne', one_mul] at hmul

/-- When `1 ≤ dim E`, there exists a unit tangent vector `v` at `x` attaining `leastRicci`. -/
theorem exists_unit_ricciTensor_eq_leastRicci (hdim : 1 ≤ Module.finrank ℝ E) (x : M) :
    ∃ v : TangentSpace I x, ‖v‖ = 1 ∧
      (CovariantDerivative.leviCivitaConnection I M).ricciTensor x v v = leastRicci I M x := by
  obtain ⟨v, hv_mem, hv_min⟩ := (isCompact_sphere (0 : TangentSpace I x) 1).exists_isMinOn
    (nonempty_sphere_tangentSpace I M hdim x) (continuous_ricciQuad I M x).continuousOn
  have hv : ‖v‖ = 1 := by simpa [Metric.mem_sphere] using hv_mem
  refine ⟨v, hv, le_antisymm ?_ (leastRicci_le I M x hv)⟩
  exact le_leastRicci_of_forall_unit I M hdim x fun w hw ↦
    hv_min (by simpa [Metric.mem_sphere] using hw)

/-- If `Ric_x(u, v) = c ⟪u, v⟫` and `1 ≤ dim E`, then `leastRicci I M x = c`. -/
theorem leastRicci_eq_of_einstein (hdim : 1 ≤ Module.finrank ℝ E) (x : M) {c : ℝ}
    (hE : ∀ u v : TangentSpace I x,
      (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v = c * inner ℝ u v) :
    leastRicci I M x = c := by
  obtain ⟨v, hv, hveq⟩ := exists_unit_ricciTensor_eq_leastRicci I M hdim x
  rw [← hveq, hE v v, real_inner_self_eq_norm_sq, hv, one_pow, mul_one]

end LeastRicci

section LeastRicciSphere

/-- On the round unit `n`-sphere with `1 ≤ n`, the least Ricci curvature equals `n - 1`. -/
@[simp]
theorem leastRicci_sphere {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)] (hn : 1 ≤ n) (p : sphere (0 : E) 1) :
    leastRicci (𝓡 n) (sphere (0 : E) 1) p = (n : ℝ) - 1 := by
  have hdim : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]; exact hn
  exact leastRicci_eq_of_einstein (𝓡 n) (sphere (0 : E) 1) hdim p
    fun u v ↦ TauCeti.ricciTensor_sphere p u v

end LeastRicciSphere

/-! ### 2. Spectral curvature operators -/

section SpectralCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The **weighted spectral scalar curvature** `-γ * (u x)⁻¹ * Δu(x) + (1 / 2) * Scal(x)`. -/
def spectralScalarCurvature (γ : ℝ) (u : M → ℝ) (x : M) : ℝ :=
  -γ * (u x)⁻¹ * laplaceBeltrami I u x +
    (1 / 2) * (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x

/-- Definitional unfolding lemma for `TauCeti.Manifold.spectralScalarCurvature`. -/
theorem spectralScalarCurvature_def (γ : ℝ) (u : M → ℝ) (x : M) :
    spectralScalarCurvature I γ u x =
      -γ * (u x)⁻¹ * laplaceBeltrami I u x +
        (1 / 2) * (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x := by
  rw [spectralScalarCurvature]

/-- The **weighted spectral Ricci curvature** `-γ * (u x)⁻¹ * Δu(x) + leastRicci(x)`. -/
def spectralRicciCurvature (γ : ℝ) (u : M → ℝ) (x : M) : ℝ :=
  -γ * (u x)⁻¹ * laplaceBeltrami I u x + leastRicci I M x

/-- Definitional unfolding lemma for `TauCeti.Manifold.spectralRicciCurvature`. -/
theorem spectralRicciCurvature_def (γ : ℝ) (u : M → ℝ) (x : M) :
    spectralRicciCurvature I γ u x =
      -γ * (u x)⁻¹ * laplaceBeltrami I u x + leastRicci I M x := by
  rw [spectralRicciCurvature]

@[simp]
theorem spectralScalarCurvature_const (γ c : ℝ) (x : M) :
    spectralScalarCurvature I γ (fun _ : M ↦ c) x =
      (1 / 2) * (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x := by
  simp [spectralScalarCurvature_def]

@[simp]
theorem spectralRicciCurvature_const (γ c : ℝ) (x : M) :
    spectralRicciCurvature I γ (fun _ : M ↦ c) x = leastRicci I M x := by
  simp [spectralRicciCurvature_def]

@[simp]
theorem spectralScalarCurvature_zero_weight (u : M → ℝ) (x : M) :
    spectralScalarCurvature I 0 u x =
      (1 / 2) * (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x := by
  simp [spectralScalarCurvature_def]

@[simp]
theorem spectralRicciCurvature_zero_weight (u : M → ℝ) (x : M) :
    spectralRicciCurvature I 0 u x = leastRicci I M x := by
  simp [spectralRicciCurvature_def]

/-- Scaling invariance of `spectralScalarCurvature` under nonzero constant multiples `c • u`. -/
theorem spectralScalarCurvature_smul (γ : ℝ) {c : ℝ} (hc : c ≠ 0) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) 2 u) (x : M) :
    spectralScalarCurvature I γ (c • u) x = spectralScalarCurvature I γ u x := by
  simp only [spectralScalarCurvature_def, Pi.smul_apply, smul_eq_mul,
    laplaceBeltrami_smul I c hu x]
  by_cases hux : u x = 0
  · simp [hux]
  · field_simp [hc, hux]

/-- Scaling invariance of `spectralRicciCurvature` under nonzero constant multiples `c • u`. -/
theorem spectralRicciCurvature_smul (γ : ℝ) {c : ℝ} (hc : c ≠ 0) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) 2 u) (x : M) :
    spectralRicciCurvature I γ (c • u) x = spectralRicciCurvature I γ u x := by
  simp only [spectralRicciCurvature_def, Pi.smul_apply, smul_eq_mul,
    laplaceBeltrami_smul I c hu x]
  by_cases hux : u x = 0
  · simp [hux]
  · field_simp [hc, hux]

/-- Pointwise comparison of `spectralRicciCurvature` against `Ric_x(v, v)` for any unit tangent
vector `v`. -/
theorem spectralRicciCurvature_le_ricciTensor (γ : ℝ) (u : M → ℝ) (x : M)
    {v : TangentSpace I x} (hv : ‖v‖ = 1) :
    spectralRicciCurvature I γ u x ≤
      -γ * (u x)⁻¹ * laplaceBeltrami I u x +
        (CovariantDerivative.leviCivitaConnection I M).ricciTensor x v v := by
  rw [spectralRicciCurvature_def]
  exact add_le_add_right (leastRicci_le I M x hv) _

/-- Cleared-denominator form of `spectralRicciCurvature_le_ricciTensor` when `0 < u x`. -/
theorem mul_spectralRicciCurvature_le_of_pos (γ : ℝ) {u : M → ℝ} {x : M} (hux : 0 < u x)
    {v : TangentSpace I x} (hv : ‖v‖ = 1) :
    u x * spectralRicciCurvature I γ u x ≤
      -γ * laplaceBeltrami I u x +
        u x * (CovariantDerivative.leviCivitaConnection I M).ricciTensor x v v := by
  have h := mul_le_mul_of_nonneg_left (spectralRicciCurvature_le_ricciTensor I γ u x hv) hux.le
  refine h.trans_eq ?_
  field_simp [hux.ne']

end SpectralCurvature

/-! ### 3. Gradient and Laplace–Beltrami chain rules -/

section GradientChainRules

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Gradient chain rule for real powers: `∇(u^p)(x) = (p * u(x)^(p-1)) • ∇u(x)` wherever `u` is
differentiable and nonvanishing. -/
theorem mgradient_rpow_const {u : M → ℝ} {x : M} (hu : MDifferentiableAt I 𝓘(ℝ) u x)
    (hu0 : u x ≠ 0) (p : ℝ) :
    mgradient I (fun y ↦ u y ^ p) x = (p * u x ^ (p - 1)) • mgradient I u x :=
  mgradient_comp_hasDerivAt (Real.hasDerivAt_rpow_const (Or.inl hu0)) hu

/-- Gradient chain rule for the exponential: `∇(exp ∘ ξ)(x) = exp(ξ(x)) • ∇ξ(x)`. -/
theorem mgradient_exp {ξ : M → ℝ} {x : M} (hξ : MDifferentiableAt I 𝓘(ℝ) ξ x) :
    mgradient I (fun y ↦ Real.exp (ξ y)) x = Real.exp (ξ x) • mgradient I ξ x :=
  mgradient_comp_hasDerivAt (Real.hasDerivAt_exp (ξ x)) hξ

end GradientChainRules

section LaplacianChainRules

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- **Laplace–Beltrami chain rule for real powers.** For a nowhere-vanishing `C²` function `u`
and any real exponent `p`,
`Δ(u^p) = p * u^(p-1) * Δu + p * (p - 1) * u^(p-2) * ‖∇u‖^2`. -/
theorem laplaceBeltrami_rpow {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u) (hu0 : ∀ y, u y ≠ 0)
    (p : ℝ) (x : M) :
    laplaceBeltrami I (fun y ↦ u y ^ p) x =
      p * u x ^ (p - 1) * laplaceBeltrami I u x +
        p * (p - 1) * u x ^ (p - 2) * ‖mgradient I u x‖ ^ 2 := by
  have hh : ContDiffOn ℝ 2 (fun t : ℝ ↦ t ^ p) ({0}ᶜ : Set ℝ) :=
    contDiffOn_id.rpow_const_of_ne fun _ ht ↦ ht
  have hd : deriv (fun t : ℝ ↦ t ^ p) = fun t ↦ p * t ^ (p - 1) :=
    funext fun t ↦ Real.deriv_rpow_const t p
  have hdd : deriv (deriv (fun t : ℝ ↦ t ^ p)) (u x) = p * (p - 1) * u x ^ (p - 2) := by
    rw [hd, ((Real.hasDerivAt_rpow_const (Or.inl (hu0 x))).const_mul p).deriv]
    rw [show p - 1 - 1 = p - 2 by ring]
    ring
  rw [show (fun y ↦ u y ^ p) = (fun t : ℝ ↦ t ^ p) ∘ u from rfl,
    laplaceBeltrami_comp I isOpen_compl_singleton hh hu hu0 x, hdd, hd]

/-- **Laplace–Beltrami chain rule for exponentials.** For a `C²` function `ξ`,
`Δ(exp ∘ ξ) = exp(ξ) * (Δξ + ‖∇ξ‖^2)`. -/
theorem laplaceBeltrami_exp {ξ : M → ℝ} (hξ : ContMDiff I 𝓘(ℝ) 2 ξ) (x : M) :
    laplaceBeltrami I (fun y ↦ Real.exp (ξ y)) x =
      Real.exp (ξ x) * (laplaceBeltrami I ξ x + ‖mgradient I ξ x‖ ^ 2) := by
  rw [show (fun y ↦ Real.exp (ξ y)) = Real.exp ∘ ξ from rfl,
    laplaceBeltrami_comp I isOpen_univ Real.contDiff_exp.contDiffOn hξ (fun _ ↦ Set.mem_univ _) x,
    Real.deriv_exp, Real.deriv_exp]
  ring

/-- Quotient-to-log Laplacian identity: `Δf / f = Δ(log f) + ‖∇(log f)‖^2`. -/
theorem laplaceBeltrami_div_eq_laplaceBeltrami_log_add_norm_sq {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hf0 : ∀ y, f y ≠ 0) (x : M) :
    laplaceBeltrami I f x / f x =
      laplaceBeltrami I (fun y ↦ Real.log (f y)) x +
        ‖mgradient I (fun y ↦ Real.log (f y)) x‖ ^ 2 := by
  rw [laplaceBeltrami_log I hf hf0 x, mgradient_log (hf.mdifferentiableAt (by simp)),
    norm_smul, Real.norm_eq_abs, mul_pow, abs_inv, inv_pow, sq_abs, inv_mul_eq_div]
  ring

/-- Quotient-to-divergence Laplacian identity: `Δf / f = div(f⁻¹ • ∇f) + ‖f⁻¹ • ∇f‖^2`. -/
theorem laplaceBeltrami_div_eq_divergence_inv_smul_add_norm_sq {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hf0 : ∀ y, f y ≠ 0) (x : M) :
    laplaceBeltrami I f x / f x =
      divergence I (fun y ↦ (f y)⁻¹ • mgradient I f y) x +
        ‖(f x)⁻¹ • mgradient I f x‖ ^ 2 := by
  have hgrad : mgradient I (fun y ↦ Real.log (f y)) = fun y ↦ (f y)⁻¹ • mgradient I f y :=
    funext fun _ ↦ mgradient_log (hf.mdifferentiableAt (by simp))
  rw [laplaceBeltrami_div_eq_laplaceBeltrami_log_add_norm_sq I hf hf0 x,
    laplaceBeltrami_def, hgrad]

end LaplacianChainRules

section ConformalPowerIdentity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Conformal Laplacian power identity.** In any dimension `n ≠ 2`, setting
`v = u ^ ((n - 2) / 2)` for a positive `C²` function `u` yields
`-(2(n-1)/(n-2)) v⁻¹ Δv + (1/2) Scal = -(n-1) u⁻¹ Δu + (1/2) Scal - ((n-1)(n-4)/2) u⁻² ‖∇u‖²`. -/
theorem spectralScalarCurvature_rpow_half_sub_two (hn : Module.finrank ℝ E ≠ 2)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u) (hu_pos : ∀ y, 0 < u y) (x : M) :
    spectralScalarCurvature I
        (2 * ((Module.finrank ℝ E : ℝ) - 1) / ((Module.finrank ℝ E : ℝ) - 2))
        (fun y ↦ u y ^ (((Module.finrank ℝ E : ℝ) - 2) / 2)) x =
      spectralScalarCurvature I ((Module.finrank ℝ E : ℝ) - 1) u x -
        ((Module.finrank ℝ E : ℝ) - 1) * ((Module.finrank ℝ E : ℝ) - 4) / 2 *
          (u x)⁻¹ ^ 2 * ‖mgradient I u x‖ ^ 2 := by
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  set p : ℝ := (n - 2) / 2
  have hn2 : n - 2 ≠ 0 := sub_ne_zero.mpr (by dsimp [n]; exact_mod_cast hn)
  have hux : 0 < u x := hu_pos x
  have hvp : (u x ^ p) ≠ 0 := (Real.rpow_pos_of_pos hux p).ne'
  have hpow1 : u x ^ (p - 1) = u x ^ p * (u x)⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hux, Real.rpow_neg_one]
  have hpow2 : u x ^ (p - 2) = u x ^ p * (u x ^ 2)⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hux, Real.rpow_neg hux.le]; norm_cast
  simp only [spectralScalarCurvature_def,
    laplaceBeltrami_rpow I hu (fun y ↦ (hu_pos y).ne') p x, hpow1, hpow2]
  simp only [p]
  field_simp [hn2, hvp, hux.ne']
  ring

end ConformalPowerIdentity

end TauCeti.Manifold

/-! ### 4. Exact conformal scalar curvature identity & Yamabe energy integration -/

namespace Bundle.ContMDiffRiemannianMetric

open TauCeti TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))

/-- **Scalar curvature of `u^2 g`.** For a smooth positive function `u` on `(M, g)` of dimension
`n = finrank ℝ E`,
`Scal^{u^2 g} = u⁻² (Scal^g - 2(n - 1) u⁻¹ Δu - (n - 1)(n - 4) u⁻² ‖∇u‖²)`. -/
theorem scalarCurvature_rescale_sq {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hu_pos : ∀ x, 0 < u x) (x : M) :
    (g.rescale (fun y ↦ u y ^ 2) (hu.pow 2) (fun y ↦ sq_pos_of_pos (hu_pos y))).scalarCurvature x =
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
      (u x)⁻¹ ^ 2 * (g.scalarCurvature x -
        2 * ((Module.finrank ℝ E : ℝ) - 1) * (u x)⁻¹ * laplaceBeltrami I u x -
        ((Module.finrank ℝ E : ℝ) - 1) * ((Module.finrank ℝ E : ℝ) - 4) *
          (u x)⁻¹ ^ 2 * ‖mgradient I u x‖ ^ 2) := by
  have hfφ : ∀ y, u y ^ 2 = Real.exp (2 * Real.log (u y)) := fun y ↦ by
    rw [mul_comm, Real.exp_mul, Real.exp_log (hu_pos y)]
    norm_cast
  dsimp only
  rw [g.scalarCurvature_rescale (hu.pow 2) (fun y ↦ sq_pos_of_pos (hu_pos y)) hfφ x]
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  rw [laplaceBeltrami_log I (hu.of_le (by simp)) (fun y ↦ (hu_pos y).ne') x,
    mgradient_log (hu.mdifferentiableAt (by simp)),
    norm_smul, Real.norm_eq_abs, mul_pow, abs_inv, inv_pow, sq_abs]
  have hux : u x ≠ 0 := (hu_pos x).ne'
  field_simp [hux]
  ring

/-- Exact pointwise identity relating the `(n - 1)`-weighted spectral scalar curvature of `u` to the
scalar curvature of the conformally rescaled metric `u^2 g`. -/
theorem spectralScalarCurvature_sub_eq_half_mul_sq_rescale_sq {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hu_pos : ∀ x, 0 < u x) (x : M) :
    (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
     spectralScalarCurvature I ((Module.finrank ℝ E : ℝ) - 1) u x -
       ((Module.finrank ℝ E : ℝ) - 1) * ((Module.finrank ℝ E : ℝ) - 4) / 2 *
         (u x)⁻¹ ^ 2 * ‖mgradient I u x‖ ^ 2) =
      (1 / 2) * u x ^ 2 *
        (g.rescale (fun y ↦ u y ^ 2) (hu.pow 2)
          (fun y ↦ sq_pos_of_pos (hu_pos y))).scalarCurvature x := by
  rw [g.scalarCurvature_rescale_sq hu hu_pos x]
  dsimp only
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  rw [spectralScalarCurvature_def, ← g.scalarCurvature_def x]
  have hux : u x ≠ 0 := (hu_pos x).ne'
  field_simp [hux]
  ring

/-- **Exact equivalence for nonnegative scalar curvature of `u^2 g`.** With `γ = n - 1`,
`spectralScalarCurvature I γ u x ≥ (γ * (γ - 3) / 2) * (u x)⁻¹ ^ 2 * ‖∇u‖ ^ 2` iff
`0 ≤ Scal^{u^2 g}(x)`. -/
theorem spectralScalarCurvature_ge_iff_scalarCurvature_rescale_sq_nonneg {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hu_pos : ∀ x, 0 < u x) (x : M) :
    let γ : ℝ := (Module.finrank ℝ E : ℝ) - 1
    (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
     γ * (γ - 3) / 2 * (u x)⁻¹ ^ 2 * ‖mgradient I u x‖ ^ 2 ≤
       spectralScalarCurvature I γ u x) ↔
      0 ≤ (g.rescale (fun y ↦ u y ^ 2) (hu.pow 2)
        (fun y ↦ sq_pos_of_pos (hu_pos y))).scalarCurvature x := by
  have hid := g.spectralScalarCurvature_sub_eq_half_mul_sq_rescale_sq hu hu_pos x
  have hpos : 0 < (1 / 2 : ℝ) * u x ^ 2 := by positivity [hu_pos x]
  dsimp only
  rw [show (Module.finrank ℝ E : ℝ) - 1 - 3 = (Module.finrank ℝ E : ℝ) - 4 by ring,
    ← sub_nonneg, hid, mul_nonneg_iff_of_pos_left hpos]

/-- **Exact equivalence for positive scalar curvature of `u^2 g`.** With `γ = n - 1`,
`spectralScalarCurvature I γ u x > (γ * (γ - 3) / 2) * (u x)⁻¹ ^ 2 * ‖∇u‖ ^ 2` iff
`0 < Scal^{u^2 g}(x)`. -/
theorem spectralScalarCurvature_gt_iff_scalarCurvature_rescale_sq_pos {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hu_pos : ∀ x, 0 < u x) (x : M) :
    let γ : ℝ := (Module.finrank ℝ E : ℝ) - 1
    (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
     γ * (γ - 3) / 2 * (u x)⁻¹ ^ 2 * ‖mgradient I u x‖ ^ 2 <
       spectralScalarCurvature I γ u x) ↔
      0 < (g.rescale (fun y ↦ u y ^ 2) (hu.pow 2)
        (fun y ↦ sq_pos_of_pos (hu_pos y))).scalarCurvature x := by
  have hid := g.spectralScalarCurvature_sub_eq_half_mul_sq_rescale_sq hu hu_pos x
  have hpos : 0 < (1 / 2 : ℝ) * u x ^ 2 := by positivity [hu_pos x]
  dsimp only
  rw [show (Module.finrank ℝ E : ℝ) - 1 - 3 = (Module.finrank ℝ E : ℝ) - 4 by ring,
    ← sub_pos, hid, mul_pos_iff_of_pos_left hpos]

/-- **Exact equivalence for zero scalar curvature of `u^2 g`.** With `γ = n - 1`,
`spectralScalarCurvature I γ u x = (γ * (γ - 3) / 2) * (u x)⁻¹ ^ 2 * ‖∇u‖ ^ 2` iff
`Scal^{u^2 g}(x) = 0`. -/
theorem spectralScalarCurvature_eq_iff_scalarCurvature_rescale_sq_eq_zero {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hu_pos : ∀ x, 0 < u x) (x : M) :
    let γ : ℝ := (Module.finrank ℝ E : ℝ) - 1
    (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
     spectralScalarCurvature I γ u x =
       γ * (γ - 3) / 2 * (u x)⁻¹ ^ 2 * ‖mgradient I u x‖ ^ 2) ↔
      (g.rescale (fun y ↦ u y ^ 2) (hu.pow 2)
        (fun y ↦ sq_pos_of_pos (hu_pos y))).scalarCurvature x = 0 := by
  have hid := g.spectralScalarCurvature_sub_eq_half_mul_sq_rescale_sq hu hu_pos x
  have hpos : (1 / 2 : ℝ) * u x ^ 2 ≠ 0 := by positivity [hu_pos x]
  dsimp only
  rw [show (Module.finrank ℝ E : ℝ) - 1 - 3 = (Module.finrank ℝ E : ℝ) - 4 by ring,
    ← sub_eq_zero, hid, mul_eq_zero, or_iff_right hpos]

/-- **Pointwise Yamabe equation.** In dimension `d ≠ 2`, for a smooth positive conformal factor
`f` and `φ = f ^ ((d - 2) / 4)`, the gradient-squared terms cancel identically:
`f * Scal^{f g} = Scal^g - (4(d - 1)/(d - 2)) * φ⁻¹ * Δφ`. -/
theorem scalarCurvature_rescale_eq_conformalLaplacian (hd : Module.finrank ℝ E ≠ 2) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x) (x : M) :
    let φ : M → ℝ := fun y ↦ f y ^ (((Module.finrank ℝ E : ℝ) - 2) / 4)
    f x * (g.rescale f hf hf_pos).scalarCurvature x =
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
      g.scalarCurvature x -
        4 * ((Module.finrank ℝ E : ℝ) - 1) / ((Module.finrank ℝ E : ℝ) - 2) *
          (φ x)⁻¹ * laplaceBeltrami I φ x := by
  dsimp only
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  set φ : M → ℝ := fun y ↦ f y ^ ((d - 2) / 4)
  have hd2 : d - 2 ≠ 0 := sub_ne_zero.mpr (by dsimp [d]; exact_mod_cast hd)
  have hφ : ContMDiff I 𝓘(ℝ) ∞ φ := hf.rpow_const_of_ne (fun y ↦ (hf_pos y).ne') _
  have hφ_pos : ∀ y, 0 < φ y := fun y ↦ Real.rpow_pos_of_pos (hf_pos y) _
  set α : M → ℝ := (2 / (d - 2)) • fun y ↦ Real.log (φ y)
  have hfα : ∀ y, f y = Real.exp (2 * α y) := fun y ↦ by
    have hmul : 2 * α y = Real.log (f y) := by
      simp only [α, φ, Pi.smul_apply, smul_eq_mul, Real.log_rpow (hf_pos y)]
      field_simp [hd2]
      ring
    rw [hmul, Real.exp_log (hf_pos y)]
  rw [g.scalarCurvature_rescale hf hf_pos hfα x, mul_inv_cancel_left₀ (hf_pos x).ne']
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have hlogC : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ Real.log (φ y)) :=
    (hφ.of_le (by simp)).log fun y ↦ (hφ_pos y).ne'
  rw [show laplaceBeltrami I α x =
      (2 / (d - 2)) * laplaceBeltrami I (fun y ↦ Real.log (φ y)) x from
      laplaceBeltrami_smul I (2 / (d - 2)) hlogC x,
    show mgradient I α x = (2 / (d - 2)) • mgradient I (fun y ↦ Real.log (φ y)) x from by
      simp only [α, mgradient_smul, Pi.smul_apply],
    laplaceBeltrami_log I (hφ.of_le (by simp)) (fun y ↦ (hφ_pos y).ne') x,
    mgradient_log (hφ.mdifferentiableAt (by simp)),
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
    abs_inv, inv_pow, sq_abs, sq_abs]
  have hφx : φ x ≠ 0 := (hφ_pos x).ne'
  change g.scalarCurvature x - 2 * (d - 1) * _ - (d - 1) * (d - 2) * _ =
    g.scalarCurvature x - 4 * (d - 1) / (d - 2) * (φ x)⁻¹ * laplaceBeltrami I φ x
  field_simp [hd2, hφx]
  ring

section ClosedYamabeEnergy

variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- The **Yamabe conformal energy** of a function `φ : M → ℝ` on a compact smooth Riemannian
manifold `(M, g)` of dimension `d`:
`∫ x, (4 * (d - 1) / (d - 2) * ‖∇φ(x)‖^2 + Scal^g(x) * φ(x)^2) dV_g`. -/
def conformalEnergy (φ : M → ℝ) : ℝ :=
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  ∫ x, (4 * ((Module.finrank ℝ E : ℝ) - 1) / ((Module.finrank ℝ E : ℝ) - 2) *
      ‖mgradient I φ x‖ ^ 2 + g.scalarCurvature x * φ x ^ 2) ∂riemannianVolume I M

/-- Definitional unfolding lemma for `Bundle.ContMDiffRiemannianMetric.conformalEnergy`. -/
theorem conformalEnergy_def (φ : M → ℝ) :
    g.conformalEnergy φ =
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
      let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
        IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
      ∫ x, (4 * ((Module.finrank ℝ E : ℝ) - 1) / ((Module.finrank ℝ E : ℝ) - 2) *
          ‖mgradient I φ x‖ ^ 2 + g.scalarCurvature x * φ x ^ 2) ∂riemannianVolume I M := by
  rw [conformalEnergy]

/-- The conformal energy of the zero function is zero. -/
@[simp]
theorem conformalEnergy_zero : g.conformalEnergy (0 : M → ℝ) = 0 := by
  rw [conformalEnergy_def]
  dsimp only
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have hz : mgradient I (0 : M → ℝ) = 0 := mgradient_const (I := I) 0
  simp [hz]

/-- Quadratic scaling of `conformalEnergy` under real scalar multiplication. -/
theorem conformalEnergy_smul (c : ℝ) (φ : M → ℝ) :
    g.conformalEnergy (c • φ) = c ^ 2 * g.conformalEnergy φ := by
  rw [conformalEnergy_def, conformalEnergy_def]
  dsimp only
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [mgradient_smul, Pi.smul_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs]
  ring

omit [T2Space M] in
private theorem integral_mul_sq_rpow_pos [Nonempty M] {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hf_pos : ∀ x, 0 < f x) (p : ℝ) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    0 < ∫ x, f x * (f x ^ p) ^ 2 ∂riemannianVolume I M := by
  dsimp only
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have hcont : Continuous (fun x ↦ f x * (f x ^ p) ^ 2) :=
    hf.continuous.mul (((hf.rpow_const_of_ne (fun y ↦ (hf_pos y).ne') p).continuous).pow 2)
  have hpos (x : M) : 0 < f x * (f x ^ p) ^ 2 :=
    mul_pos (hf_pos x) (sq_pos_of_pos (Real.rpow_pos_of_pos (hf_pos x) p))
  obtain ⟨x₀⟩ := ‹Nonempty M›
  exact hcont.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (HasCompactSupport.of_compactSpace _) (fun x ↦ (hpos x).le) (hpos x₀).ne'

variable [I.Boundaryless]

/-- **Integrated Yamabe energy identity (under standard Lean axioms).** On a closed boundaryless
smooth Riemannian
manifold `(M, g)` of dimension `d ≠ 2`, for any smooth positive conformal factor `f` and
`φ = f ^ ((d - 2) / 4)`,
`∫ ((4(d-1)/(d-2)) ‖∇φ‖² + Scal^g φ²) dV_g = ∫ (Scal^{f g} * f * φ²) dV_g`. -/
theorem integral_conformalEnergy_eq_integral_scalarCurvature_rescale
    (hd : Module.finrank ℝ E ≠ 2) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hf_pos : ∀ x, 0 < f x) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    let φ : M → ℝ := fun y ↦ f y ^ (((Module.finrank ℝ E : ℝ) - 2) / 4)
    ∫ x, (4 * ((Module.finrank ℝ E : ℝ) - 1) / ((Module.finrank ℝ E : ℝ) - 2) *
        ‖mgradient I φ x‖ ^ 2 + g.scalarCurvature x * φ x ^ 2) ∂riemannianVolume I M =
      ∫ x, (g.rescale f hf hf_pos).scalarCurvature x * f x * φ x ^ 2 ∂riemannianVolume I M := by
  dsimp only
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  set c : ℝ := 4 * ((Module.finrank ℝ E : ℝ) - 1) / ((Module.finrank ℝ E : ℝ) - 2)
  set φ : M → ℝ := fun y ↦ f y ^ (((Module.finrank ℝ E : ℝ) - 2) / 4)
  have hφ : ContMDiff I 𝓘(ℝ) ∞ φ := hf.rpow_const_of_ne (fun y ↦ (hf_pos y).ne') _
  have hφ_pos : ∀ y, 0 < φ y := fun y ↦ Real.rpow_pos_of_pos (hf_pos y) _
  have hφ1 : ContMDiff I 𝓘(ℝ) 1 φ := hφ.of_le (by simp)
  have hφ2 : ContMDiff I 𝓘(ℝ) 2 φ := hφ.of_le (by simp)
  have hpt (x : M) : (g.rescale f hf hf_pos).scalarCurvature x * f x * φ x ^ 2 =
      g.scalarCurvature x * φ x ^ 2 - c * (φ x * laplaceBeltrami I φ x) := by
    have h := g.scalarCurvature_rescale_eq_conformalLaplacian hd hf hf_pos x
    dsimp only at h
    have hφx : φ x ≠ 0 := (hφ_pos x).ne'
    calc (g.rescale f hf hf_pos).scalarCurvature x * f x * φ x ^ 2
        = f x * (g.rescale f hf hf_pos).scalarCurvature x * φ x ^ 2 := by ring
      _ = (g.scalarCurvature x - c * (φ x)⁻¹ * laplaceBeltrami I φ x) * φ x ^ 2 :=
            congrArg (· * φ x ^ 2) h
      _ = g.scalarCurvature x * φ x ^ 2 - c * (φ x * laplaceBeltrami I φ x) := by
            field_simp [hφx]
  have hint_grad : Integrable (fun x ↦ c * ‖mgradient I φ x‖ ^ 2) (riemannianVolume I M) :=
    (continuous_const.mul (continuous_norm_sq_mgradient hφ1)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_scal : Integrable (fun x ↦ g.scalarCurvature x * φ x ^ 2) (riemannianVolume I M) :=
    (g.continuous_scalarCurvature.mul (hφ.continuous.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_lap : Integrable (fun x ↦ c * (φ x * laplaceBeltrami I φ x)) (riemannianVolume I M) :=
    (continuous_const.mul (hφ.continuous.mul
      (continuous_laplaceBeltrami hφ2))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hibp : ∫ x, φ x * laplaceBeltrami I φ x ∂riemannianVolume I M =
      -∫ x, ‖mgradient I φ x‖ ^ 2 ∂riemannianVolume I M := by
    simpa only [real_inner_self_eq_norm_sq] using
      integral_mul_laplaceBeltrami hφ1 (HasCompactSupport.of_compactSpace φ) hφ2
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_sub hint_scal hint_lap,
    integral_add hint_grad hint_scal, integral_const_mul, integral_const_mul, hibp]
  ring

/-- Concise form of the Yamabe energy identity in terms of `g.conformalEnergy`. -/
theorem conformalEnergy_eq_integral_scalarCurvature_rescale (hd : Module.finrank ℝ E ≠ 2)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x) :
    let φ : M → ℝ := fun y ↦ f y ^ (((Module.finrank ℝ E : ℝ) - 2) / 4)
    g.conformalEnergy φ =
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
      let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
        IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
      ∫ x, (g.rescale f hf hf_pos).scalarCurvature x * f x * φ x ^ 2 ∂riemannianVolume I M := by
  dsimp only
  rw [conformalEnergy_def]
  exact g.integral_conformalEnergy_eq_integral_scalarCurvature_rescale hd hf hf_pos

/-- When `f g` has constant scalar curvature `c`, `g.conformalEnergy φ = c * ∫ (f * φ²)`. -/
theorem conformalEnergy_eq_const_mul_of_const_scalarCurvature (hd : Module.finrank ℝ E ≠ 2)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x) {c : ℝ}
    (hc : ∀ x, (g.rescale f hf hf_pos).scalarCurvature x = c) :
    let φ : M → ℝ := fun y ↦ f y ^ (((Module.finrank ℝ E : ℝ) - 2) / 4)
    g.conformalEnergy φ =
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
      let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
        IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
      c * ∫ x, f x * φ x ^ 2 ∂riemannianVolume I M := by
  dsimp only
  rw [g.conformalEnergy_eq_integral_scalarCurvature_rescale hd hf hf_pos, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by dsimp only; rw [hc x, mul_assoc])

/-- If `f g` has constant scalar curvature `c` on a nonempty closed boundaryless manifold of
dimension `d ≠ 2`, then `c > 0` iff the Yamabe energy of `φ = f ^ ((d - 2) / 4)` is positive. -/
theorem const_scalarCurvature_pos_iff_conformalEnergy_pos [Nonempty M]
    (hd : Module.finrank ℝ E ≠ 2) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hf_pos : ∀ x, 0 < f x) {c : ℝ}
    (hc : ∀ x, (g.rescale f hf hf_pos).scalarCurvature x = c) :
    0 < c ↔ 0 < g.conformalEnergy (fun y ↦ f y ^ (((Module.finrank ℝ E : ℝ) - 2) / 4)) := by
  have hW := g.integral_mul_sq_rpow_pos hf hf_pos (((Module.finrank ℝ E : ℝ) - 2) / 4)
  dsimp only at hW
  rw [g.conformalEnergy_eq_const_mul_of_const_scalarCurvature hd hf hf_pos hc,
    mul_pos_iff_of_pos_right hW]

/-- If `f g` has constant scalar curvature `c` on a nonempty closed boundaryless manifold of
dimension `d ≠ 2`, then `c = 0` iff the Yamabe energy of `φ = f ^ ((d - 2) / 4)` is zero. -/
theorem const_scalarCurvature_eq_zero_iff_conformalEnergy_eq_zero [Nonempty M]
    (hd : Module.finrank ℝ E ≠ 2) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hf_pos : ∀ x, 0 < f x) {c : ℝ}
    (hc : ∀ x, (g.rescale f hf hf_pos).scalarCurvature x = c) :
    c = 0 ↔ g.conformalEnergy (fun y ↦ f y ^ (((Module.finrank ℝ E : ℝ) - 2) / 4)) = 0 := by
  have hW := g.integral_mul_sq_rpow_pos hf hf_pos (((Module.finrank ℝ E : ℝ) - 2) / 4)
  dsimp only at hW
  rw [g.conformalEnergy_eq_const_mul_of_const_scalarCurvature hd hf hf_pos hc, mul_eq_zero,
    or_iff_left hW.ne']

/-- If `f g` has constant scalar curvature `c` on a nonempty closed boundaryless manifold of
dimension `d ≠ 2`, then `c ≤ 0` iff the Yamabe energy of `φ = f ^ ((d - 2) / 4)` is nonpositive. -/
theorem const_scalarCurvature_nonpos_iff_conformalEnergy_nonpos [Nonempty M]
    (hd : Module.finrank ℝ E ≠ 2) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hf_pos : ∀ x, 0 < f x) {c : ℝ}
    (hc : ∀ x, (g.rescale f hf hf_pos).scalarCurvature x = c) :
    c ≤ 0 ↔ g.conformalEnergy (fun y ↦ f y ^ (((Module.finrank ℝ E : ℝ) - 2) / 4)) ≤ 0 := by
  rw [← not_lt, ← not_lt]
  exact not_congr (g.const_scalarCurvature_pos_iff_conformalEnergy_pos hd hf hf_pos hc)

/-- Directional corollary: positive conformal energy forces positive constant scalar curvature. -/
theorem const_scalarCurvature_pos_of_conformalEnergy_pos [Nonempty M]
    (hd : Module.finrank ℝ E ≠ 2) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hf_pos : ∀ x, 0 < f x) {c : ℝ}
    (hc : ∀ x, (g.rescale f hf hf_pos).scalarCurvature x = c)
    (hE : 0 < g.conformalEnergy (fun y ↦ f y ^ (((Module.finrank ℝ E : ℝ) - 2) / 4))) :
    0 < c :=
  (g.const_scalarCurvature_pos_iff_conformalEnergy_pos hd hf hf_pos hc).mpr hE

/-- Directional corollary: nonpositive constant scalar curvature forces nonpositive conformal
energy. -/
theorem conformalEnergy_nonpos_of_const_scalarCurvature_nonpos [Nonempty M]
    (hd : Module.finrank ℝ E ≠ 2) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hf_pos : ∀ x, 0 < f x) {c : ℝ}
    (hc : ∀ x, (g.rescale f hf hf_pos).scalarCurvature x = c) (hc0 : c ≤ 0) :
    g.conformalEnergy (fun y ↦ f y ^ (((Module.finrank ℝ E : ℝ) - 2) / 4)) ≤ 0 :=
  (g.const_scalarCurvature_nonpos_iff_conformalEnergy_nonpos hd hf hf_pos hc).mp hc0

end ClosedYamabeEnergy

end Bundle.ContMDiffRiemannianMetric

/-! ### 5. Reusable integrating-factor ODE monotonicity lemma -/

namespace TauCeti.Manifold

section IntegratingFactorODE

private theorem continuousOn_intervalIntegral_of_continuousOn {s : Set ℝ} (hs : Convex ℝ s)
    {t₀ : ℝ} (ht₀ : t₀ ∈ s) {Ψ : ℝ → ℝ} (hΨ : ContinuousOn Ψ s) :
    ContinuousOn (fun t ↦ ∫ τ in t₀..t, Ψ τ) s := by
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hΨδ⟩ := (Metric.continuousWithinAt_iff.mp (hΨ t ht)) 1 zero_lt_one
  set M : ℝ := ‖Ψ t‖ + 1
  have hM : 0 < M := by positivity
  refine ⟨min δ (ε / M), lt_min hδ (div_pos hε hM), fun y hy hyt ↦ ?_⟩
  have hdiff : (∫ τ in t₀..y, Ψ τ) - (∫ τ in t₀..t, Ψ τ) = ∫ τ in t..y, Ψ τ := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      ((hΨ.mono (hs.ordConnected.uIcc_subset ht₀ ht)).intervalIntegrable (μ := volume))
      ((hΨ.mono (hs.ordConnected.uIcc_subset ht hy)).intervalIntegrable (μ := volume))
    linarith
  have hbound : ∀ z ∈ Set.uIoc t y, ‖Ψ z‖ ≤ M := fun z hz ↦ by
    have hz_ucc := Set.uIoc_subset_uIcc hz
    have hdist_le : dist z t ≤ dist y t := by
      rw [Real.dist_eq, Real.dist_eq]
      rcases le_total t y with hty | hyt'
      · rw [Set.uIcc_of_le hty] at hz_ucc
        rw [abs_of_nonneg (sub_nonneg.mpr hz_ucc.1), abs_of_nonneg (sub_nonneg.mpr hty)]
        linarith [hz_ucc.2]
      · rw [Set.uIcc_of_ge hyt'] at hz_ucc
        rw [abs_of_nonpos (sub_nonpos.mpr hz_ucc.2), abs_of_nonpos (sub_nonpos.mpr hyt')]
        linarith [hz_ucc.1]
    have h1 := hΨδ (hs.ordConnected.uIcc_subset ht hy hz_ucc)
      (hdist_le.trans_lt (hyt.trans_le (min_le_left _ _)))
    rw [dist_eq_norm] at h1
    linarith [norm_sub_norm_le (Ψ z) (Ψ t)]
  rw [dist_eq_norm, hdiff]
  calc ‖∫ τ in t..y, Ψ τ‖ ≤ M * |y - t| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = M * dist y t := by rw [Real.dist_eq]
    _ < M * (ε / M) := mul_lt_mul_of_pos_left (hyt.trans_le (min_le_right _ _)) hM
    _ = ε := mul_div_cancel₀ ε hM.ne'

/-- **Integrating-factor product rule.** If `Ψ` is continuous on a convex set `s ⊆ ℝ`, `t₀ ∈ s`,
`t ∈ interior s`, and `f` has derivative `f'` at `t`, then
`t ↦ exp (∫ τ in t₀..t, Ψ τ) * f t` has derivative `exp (∫ τ in t₀..t, Ψ τ) * (f' + Ψ t * f t)`. -/
theorem hasDerivAt_exp_integral_mul {s : Set ℝ} (hs : Convex ℝ s) {t₀ t f' : ℝ}
    (ht₀ : t₀ ∈ s) (ht : t ∈ interior s) {Ψ f : ℝ → ℝ}
    (hΨ : ContinuousOn Ψ s) (hf : HasDerivAt f f' t) :
    HasDerivAt (fun x ↦ Real.exp (∫ τ in t₀..x, Ψ τ) * f x)
      (Real.exp (∫ τ in t₀..t, Ψ τ) * (f' + Ψ t * f t)) t := by
  have hint : IntervalIntegrable Ψ volume t₀ t :=
    (hΨ.mono (hs.ordConnected.uIcc_subset ht₀ (interior_subset ht))).intervalIntegrable
  have hcont : ContinuousAt Ψ t := hΨ.continuousAt (mem_interior_iff_mem_nhds.mp ht)
  have hmeas : StronglyMeasurableAtFilter Ψ (𝓝 t) :=
    (hΨ.mono interior_subset).stronglyMeasurableAtFilter isOpen_interior t ht
  have hI : HasDerivAt (fun x ↦ ∫ τ in t₀..x, Ψ τ) (Ψ t) t :=
    intervalIntegral.integral_hasDerivAt_right hint hmeas hcont
  have hprod := hI.exp.mul hf
  convert hprod using 1
  ring

/-- **Integrating-factor monotonicity.** If `Ψ` is continuous on a convex set `s ⊆ ℝ` containing
`t₀`, `f` is continuous on `s`, and `f' t + Ψ t * f t ≤ 0` on `interior s`, then
`t ↦ exp (∫ τ in t₀..t, Ψ τ) * f t` is antitone on `s`. -/
theorem antitoneOn_exp_integral_mul {s : Set ℝ} (hs : Convex ℝ s) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    {Ψ f f' : ℝ → ℝ} (hΨ : ContinuousOn Ψ s) (hf_cont : ContinuousOn f s)
    (hf : ∀ t ∈ interior s, HasDerivAt f (f' t) t)
    (hineq : ∀ t ∈ interior s, f' t + Ψ t * f t ≤ 0) :
    AntitoneOn (fun t ↦ Real.exp (∫ τ in t₀..t, Ψ τ) * f t) s := by
  have hcont : ContinuousOn (fun t ↦ Real.exp (∫ τ in t₀..t, Ψ τ) * f t) s :=
    (Real.continuous_exp.comp_continuousOn
      (continuousOn_intervalIntegral_of_continuousOn hs ht₀ hΨ)).mul hf_cont
  have hdiff : DifferentiableOn ℝ (fun t ↦ Real.exp (∫ τ in t₀..t, Ψ τ) * f t) (interior s) :=
    fun t ht ↦ (hasDerivAt_exp_integral_mul hs ht₀ ht hΨ
      (hf t ht)).differentiableAt.differentiableWithinAt
  refine antitoneOn_of_deriv_nonpos hs hcont hdiff fun t ht ↦ ?_
  rw [(hasDerivAt_exp_integral_mul hs ht₀ ht hΨ (hf t ht)).deriv]
  exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hineq t ht)

/-- **Zero-crossing sign comparison via integrating factor.** On an open interval `Ioo a b`,
if `t₀ ∈ Ioo a b`, `f t₀ = 0`, `Ψ` is continuous on `Ioo a b`, and `f' t + Ψ t * f t ≤ 0` for all
`t ∈ Ioo a b`, then `f t ≤ 0` for `t ∈ Ico t₀ b` and `0 ≤ f t` for `t ∈ Ioc a t₀`. -/
theorem nonpos_right_and_nonneg_left_of_deriv_add_mul_le {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Ioo a b) {Ψ f f' : ℝ → ℝ} (hΨ : ContinuousOn Ψ (Set.Ioo a b))
    (hf : ∀ t ∈ Set.Ioo a b, HasDerivAt f (f' t) t) (hf₀ : f t₀ = 0)
    (hineq : ∀ t ∈ Set.Ioo a b, f' t + Ψ t * f t ≤ 0) :
    (∀ t ∈ Set.Ico t₀ b, f t ≤ 0) ∧ (∀ t ∈ Set.Ioc a t₀, 0 ≤ f t) := by
  have hint_eq : interior (Set.Ioo a b) = Set.Ioo a b := isOpen_Ioo.interior_eq
  have hf_cont : ContinuousOn f (Set.Ioo a b) :=
    fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt
  have hanti : AntitoneOn (fun t ↦ Real.exp (∫ τ in t₀..t, Ψ τ) * f t) (Set.Ioo a b) :=
    antitoneOn_exp_integral_mul (convex_Ioo a b) ht₀ hΨ hf_cont
      (by rwa [hint_eq]) (by rwa [hint_eq])
  have hval : Real.exp (∫ τ in t₀..t₀, Ψ τ) * f t₀ = 0 := by simp [hf₀]
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hle := hanti ht₀ ⟨ht₀.1.trans_le ht.1, ht.2⟩ ht.1
    dsimp only at hle
    rw [hval] at hle
    exact nonpos_of_mul_nonpos_right hle (Real.exp_pos _)
  · have hle := hanti ⟨ht.1, ht.2.trans_lt ht₀.2⟩ ht₀ ht.2
    dsimp only at hle
    rw [hval] at hle
    exact nonneg_of_mul_nonneg_right hle (Real.exp_pos _)

end IntegratingFactorODE

/-! ### 6. Concrete `[Nontrivial]` witnesses -/

section Witnesses

/-- Concrete witness: the least Ricci curvature of the round unit `2`-sphere `S²` is `1`. -/
theorem leastRicci_sphere_two (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    leastRicci (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) p = 1 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  rw [leastRicci_sphere (by norm_num : 1 ≤ 2) p]
  norm_num

/-- Concrete witness: the least Ricci curvature of the round unit `4`-sphere `S⁴` is `3`. -/
theorem leastRicci_sphere_four (p : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) = 4 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    leastRicci (𝓡 4) (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) p = 3 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) = 4 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  rw [leastRicci_sphere (by norm_num : 1 ≤ 4) p]
  norm_num

/-- Concrete ODE witness (`Ψ(t) = 1`, `f(t) = -t` on `(-1, 1)` with `t₀ = 0`). -/
theorem ode_monotonicity_witness_linear :
    (∀ t ∈ Set.Ico (0 : ℝ) 1, -t ≤ 0) ∧ (∀ t ∈ Set.Ioc (-1 : ℝ) 0, 0 ≤ -t) :=
  nonpos_right_and_nonneg_left_of_deriv_add_mul_le (a := -1) (b := 1) (t₀ := 0)
    (by norm_num) (Ψ := fun _ ↦ 1) (f := fun t ↦ -t) (f' := fun _ ↦ -1)
    continuousOn_const (fun t _ ↦ (hasDerivAt_id t).neg) neg_zero
    (fun t ht ↦ by linarith [ht.1])

end Witnesses

end TauCeti.Manifold

end
