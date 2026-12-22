module

public import PaperLib.Geometry.Riemannian.FlatTorus
public import PaperLib.Geometry.RiemannianMetric.DistanceVolume
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Scaling
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Conformal

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.Matrix.Trace
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Relative Spectral Geometry, Hilbert–Schmidt Metric Norms, and Cotangent Inequalities

For `C^k` Riemannian metrics `g₀, g, g₁, g₂` (of any smoothness `k : ℕ∞ω`, including `k = 0`) on a
`C¹` manifold `M` modelled on a finite-dimensional real normed space `E`, this module develops the
pointwise linear-algebraic and spectral comparison calculus without installing a global
`RiemannianBundle` instance on `M`:

* **Dual metric on cotangent fibres:** `cotangentNorm`, `cotangentInner`, and
  `cotangentInnerBilin`, agreeing with the gradient norm on `TauCeti.WithMetric g`, continuous on
  differentials of `C¹` functions, and scaling by `c ^ (-1/2)` under constant rescaling.
* **Relative metric endomorphism:** `g₀.relativeEndo g x : TangentSpace I x →ₗ[ℝ] TangentSpace I x`,
  characterized by `g₀(T u, v) = g(u, v)`, symmetric and positive definite for both `g₀` and `g`,
  inverting under `g₀ ↔ g`, and satisfying `det T = (g₀.volumeRatio g x) ^ 2`.
* **Hilbert–Schmidt norms and determinants:** `metricNorm`, `invMetricNorm`, `metricDiffNorm`,
  `invMetricDiffNorm`, `metricDet`, `invMetricDet`, the duality identities
  `g₀.invMetricNorm g x = g.metricNorm g₀ x` and
  `g.invMetricDiffNorm g g₀ x = g₀.metricDiffNorm g g₀ x`, and continuity on `M` for every `k`.
* **Simultaneous diagonalization and continuous ordered eigenvalues:** `relativeEigenvalues`
  (`0 < λ₀ ≤ ⋯ ≤ λ_{n-1}`), `exists_orthonormalBasis_diagonalize`, continuity of each ordered
  eigenvalue via symmetric matrix square-root conjugation and Weyl's inequality, and the pointwise
  `L^p` gradient-norm perturbation bound `abs_rpow_volumeRatio_mul_cotangentNorm_sub_le`.
* **Determinant–norm AM–GM bounds and cotangent Cauchy–Schwarz:** sharp AM–GM bounds controlling
  `metricDet`, `invMetricDet`, `volumeRatio`, and `volumeRatio⁻¹` by powers of `metricNorm` and
  `invMetricNorm`; Hilbert–Schmidt cotangent bilinear norm `cotangentBilinNorm` and quadratic
  perturbation estimates.
* **Constant rescaling of `edist` and `volume`**, plus a non-degenerate witness on
  `UnitAddTorus (Fin 3)`.

All results hold under standard Lean axioms.

## References

* Brian Allen, Edward Bryden, *Exploring a modification of dp convergence*, arXiv:2311.13450
  (2023) (source licensed under CC BY 4.0).
-/

public section

open Bundle Filter Manifold MeasureTheory Set TopologicalSpace TauCeti
open scoped ContDiff ENNReal Manifold Matrix NNReal Topology

noncomputable section

namespace Bundle.ContMDiffRiemannianMetric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {k : ℕ∞ω}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-! ### 1. Cotangent norm and inner product -/

section CotangentBasic
variable (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))

/-- Pointwise dual (cotangent) operator norm `|α|_g` of `α : TangentSpace I x →L[ℝ] ℝ`. -/
def cotangentNorm (x : M) (α : TangentSpace I x →L[ℝ] ℝ) : ℝ :=
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  ‖α‖

/-- Unfolding identity for `cotangentNorm`. -/
theorem cotangentNorm_def (x : M) (α : TangentSpace I x →L[ℝ] ℝ) :
    g.cotangentNorm x α =
      (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
      ‖α‖) := by rw [cotangentNorm]

/-- Nonnegativity of `cotangentNorm`. -/
theorem cotangentNorm_nonneg (x : M) (α : TangentSpace I x →L[ℝ] ℝ) :
    0 ≤ g.cotangentNorm x α := by
  rw [cotangentNorm_def]
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  exact norm_nonneg α

/-- The cotangent norm of `0` is `0`. -/
@[simp]
theorem cotangentNorm_zero (x : M) : g.cotangentNorm x 0 = 0 := by
  rw [cotangentNorm_def]
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  exact norm_zero

/-- Negation invariance of `cotangentNorm`. -/
@[simp]
theorem cotangentNorm_neg (x : M) (α : TangentSpace I x →L[ℝ] ℝ) :
    g.cotangentNorm x (-α) = g.cotangentNorm x α := by
  rw [cotangentNorm_def, cotangentNorm_def]
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  exact norm_neg α

/-- Positive homogeneity of `cotangentNorm`. -/
@[simp]
theorem cotangentNorm_smul (x : M) (c : ℝ) (α : TangentSpace I x →L[ℝ] ℝ) :
    g.cotangentNorm x (c • α) = |c| * g.cotangentNorm x α := by
  rw [cotangentNorm_def, cotangentNorm_def]
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  simpa [Real.norm_eq_abs] using norm_smul c α

/-- Triangle inequality for `cotangentNorm`. -/
theorem cotangentNorm_add_le (x : M) (α β : TangentSpace I x →L[ℝ] ℝ) :
    g.cotangentNorm x (α + β) ≤ g.cotangentNorm x α + g.cotangentNorm x β := by
  rw [cotangentNorm_def, cotangentNorm_def, cotangentNorm_def]
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  exact norm_add_le α β

/-- Definiteness of `cotangentNorm`. -/
@[simp]
theorem cotangentNorm_eq_zero_iff (x : M) (α : TangentSpace I x →L[ℝ] ℝ) :
    g.cotangentNorm x α = 0 ↔ α = 0 := by
  rw [cotangentNorm_def]
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  exact norm_eq_zero

/-- Dual pairing bound `|α v| ≤ |α|_g √(g(v, v))`. -/
theorem cotangentNorm_apply_le (x : M) (α : TangentSpace I x →L[ℝ] ℝ) (v : TangentSpace I x) :
    |α v| ≤ g.cotangentNorm x α * Real.sqrt (g.inner x v v) := by
  rw [cotangentNorm_def]
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  have h := ContinuousLinearMap.le_opNorm α v
  rwa [Real.norm_eq_abs, norm_eq_sqrt_real_inner (x := v), inner_riemannianBundle] at h

end CotangentBasic

section CotangentFiniteDim
variable [FiniteDimensional ℝ E]
  (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))

/-- `g.cotangentNorm x α` equals the norm of the Riesz dual of `α` under `g`. -/
theorem cotangentNorm_eq_norm_rieszDual (x : M) (α : TangentSpace I x →L[ℝ] ℝ) :
    g.cotangentNorm x α =
      (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
      ‖Riemannian.Tensor.rieszDual (I := I) x α‖) := by
  rw [cotangentNorm_def]
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  exact ((Riemannian.Tensor.rieszDual (I := I) x).norm_map α).symm

/-- Agreement of `g.cotangentNorm x α` with the operator norm on `TauCeti.WithMetric g`. -/
theorem cotangentNorm_eq_norm_withMetric (x : M) (α : TangentSpace I x →L[ℝ] ℝ) :
    g.cotangentNorm x α =
      ‖α.comp (mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric g x))‖ := by
  rw [cotangentNorm_def]
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  have hnorm_of (v : TangentSpace I (WithMetric.toWithMetric g x)) :
      ‖mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric g x) v‖ = ‖v‖ := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, WithMetric.inner_def,
      WithMetric.ofWithMetric_toWithMetric, inner_riemannianBundle]
  have hnorm_to (v : TangentSpace I x) :
      ‖mfderiv I I (WithMetric.toWithMetric g) x v‖ = ‖v‖ := by
    rw [← hnorm_of, WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg _) fun v ↦ ?_
    have h1 := ContinuousLinearMap.le_opNorm
      (α.comp (mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric g x)))
      (mfderiv I I (WithMetric.toWithMetric g) x v)
    rwa [ContinuousLinearMap.comp_apply, WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric,
      hnorm_to] at h1
  · refine ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg _) fun v ↦ ?_
    have h1 := ContinuousLinearMap.le_opNorm α
      (mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric g x) v)
    rw [hnorm_of] at h1
    exact h1

/-- `g.cotangentNorm x (mvfderiv I f x)` equals the gradient norm on `TauCeti.WithMetric g`. -/
theorem cotangentNorm_mvfderiv_eq_norm_mgradient (f : M → ℝ) (x : M) :
    g.cotangentNorm x (mvfderiv I f x) =
      ‖TauCeti.Manifold.mgradient I (f ∘ WithMetric.ofWithMetric)
        (WithMetric.toWithMetric g x)‖ := by
  rw [cotangentNorm_eq_norm_withMetric, ← WithMetric.ofWithMetric_toWithMetric (g := g) x,
    ← WithMetric.mvfderiv_comp_ofWithMetric f (WithMetric.toWithMetric g x),
    ← TauCeti.Manifold.norm_mgradient_eq_norm_mvfderiv]

/-- Continuity of `x ↦ g.cotangentNorm x (mvfderiv I f x)` for `C¹` functions `f : M → ℝ`. -/
theorem continuous_cotangentNorm_mvfderiv {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f) :
    Continuous fun x ↦ g.cotangentNorm x (mvfderiv I f x) :=
  ((TauCeti.Manifold.continuous_norm_mgradient (I := I)
    (hf.comp WithMetric.contMDiff_ofWithMetric)).comp
      (WithMetric.continuous_toWithMetric (g := g))).congr fun x ↦
    (g.cotangentNorm_mvfderiv_eq_norm_mgradient f x).symm

/-- Constant rescaling law: multiplying `g` by `c > 0` scales `cotangentNorm` by `c ^ (-1/2)`. -/
theorem cotangentNorm_rescale_const {c : ℝ} (hc : 0 < c) (x : M) (α : TangentSpace I x →L[ℝ] ℝ) :
    (g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc).cotangentNorm x α =
      c ^ (-(1 / 2 : ℝ)) * g.cotangentNorm x α := by
  rw [cotangentNorm_eq_norm_withMetric, cotangentNorm_eq_norm_withMetric,
    WithMetric.norm_covector_rescale (g := g) (f := fun _ ↦ c)
      (hf := contMDiff_const) (hf_pos := fun _ ↦ hc) x α,
    Real.sqrt_eq_rpow, ← Real.rpow_neg hc.le]

/-- Pointwise dual (cotangent) inner product `g⁻¹(α, β)` of two covectors. -/
def cotangentInner (x : M) (α β : TangentSpace I x →L[ℝ] ℝ) : ℝ :=
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  g.inner x (Riemannian.Tensor.rieszDual (I := I) x α)
    (Riemannian.Tensor.rieszDual (I := I) x β)

/-- Unfolding identity for `cotangentInner`. -/
theorem cotangentInner_def (x : M) (α β : TangentSpace I x →L[ℝ] ℝ) :
    g.cotangentInner x α β =
      (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
      g.inner x (Riemannian.Tensor.rieszDual (I := I) x α)
        (Riemannian.Tensor.rieszDual (I := I) x β)) := by rw [cotangentInner]

/-- Evaluation identity `g⁻¹(α, β) = α(β♯)`. -/
theorem cotangentInner_eq_apply_rieszDual (x : M) (α β : TangentSpace I x →L[ℝ] ℝ) :
    g.cotangentInner x α β =
      (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
      α (Riemannian.Tensor.rieszDual (I := I) x β)) := by
  rw [cotangentInner_def]
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  rw [← inner_riemannianBundle, Riemannian.Tensor.inner_rieszDual]

/-- Symmetry of the cotangent inner product. -/
theorem cotangentInner_comm (x : M) (α β : TangentSpace I x →L[ℝ] ℝ) :
    g.cotangentInner x α β = g.cotangentInner x β α := by
  rw [cotangentInner_def, cotangentInner_def]
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  exact g.symm x _ _

/-- Self-pairing of a covector equals its squared cotangent norm. -/
@[simp]
theorem cotangentInner_self_eq_sq (x : M) (α : TangentSpace I x →L[ℝ] ℝ) :
    g.cotangentInner x α α = (g.cotangentNorm x α) ^ 2 := by
  rw [cotangentInner_eq_apply_rieszDual, cotangentNorm_def]
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  exact (Riemannian.Tensor.norm_sq_eq_apply_rieszDual (I := I) α).symm

/-- Left additivity of `cotangentInner`. -/
theorem cotangentInner_add_left (x : M) (α₁ α₂ β : TangentSpace I x →L[ℝ] ℝ) :
    g.cotangentInner x (α₁ + α₂) β = g.cotangentInner x α₁ β + g.cotangentInner x α₂ β := by
  rw [cotangentInner_eq_apply_rieszDual, cotangentInner_eq_apply_rieszDual,
    cotangentInner_eq_apply_rieszDual]; rfl

/-- Left scalar linearity of `cotangentInner`. -/
theorem cotangentInner_smul_left (x : M) (c : ℝ) (α β : TangentSpace I x →L[ℝ] ℝ) :
    g.cotangentInner x (c • α) β = c * g.cotangentInner x α β := by
  rw [cotangentInner_eq_apply_rieszDual, cotangentInner_eq_apply_rieszDual]; rfl

/-- Right additivity of `cotangentInner`. -/
theorem cotangentInner_add_right (x : M) (α β₁ β₂ : TangentSpace I x →L[ℝ] ℝ) :
    g.cotangentInner x α (β₁ + β₂) = g.cotangentInner x α β₁ + g.cotangentInner x α β₂ := by
  rw [cotangentInner_comm, cotangentInner_add_left, cotangentInner_comm g x β₁,
    cotangentInner_comm g x β₂]

/-- Right scalar linearity of `cotangentInner`. -/
theorem cotangentInner_smul_right (x : M) (c : ℝ) (α β : TangentSpace I x →L[ℝ] ℝ) :
    g.cotangentInner x α (c • β) = c * g.cotangentInner x α β := by
  rw [cotangentInner_comm, cotangentInner_smul_left, cotangentInner_comm]

/-- The dual metric `g⁻¹` packaged as a bilinear form on `T_x^* M`. -/
def cotangentInnerBilin (x : M) :
    (TangentSpace I x →L[ℝ] ℝ) →ₗ[ℝ] (TangentSpace I x →L[ℝ] ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (g.cotangentInner x) (g.cotangentInner_add_left x)
    (g.cotangentInner_smul_left x) (g.cotangentInner_add_right x) (g.cotangentInner_smul_right x)

/-- Evaluation of `cotangentInnerBilin`. -/
@[simp]
theorem cotangentInnerBilin_apply (x : M) (α β : TangentSpace I x →L[ℝ] ℝ) :
    g.cotangentInnerBilin x α β = g.cotangentInner x α β := by rw [cotangentInnerBilin]; rfl

end CotangentFiniteDim

/-! ### 2. Relative metric endomorphism -/

section RelativeEndo
variable [FiniteDimensional ℝ E]
  (g₀ g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))

/-- Relative metric endomorphism `T_{g₀}(g)(x) : T_x M →ₗ[ℝ] T_x M`, characterized by
`g₀(T_{g₀}(g) u, v) = g(u, v)`. -/
def relativeEndo (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g₀.toRiemannianMetric⟩
  (Riemannian.Tensor.rieszDual (I := I) x).toLinearMap.comp
    (g.inner x : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ).toLinearMap

/-- Unfolding identity for `relativeEndo`. -/
theorem relativeEndo_def (x : M) :
    g₀.relativeEndo g x =
      (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g₀.toRiemannianMetric⟩
      (Riemannian.Tensor.rieszDual (I := I) x).toLinearMap.comp
        (g.inner x : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ).toLinearMap) := by
  rw [relativeEndo]

/-- Left inner-product characterization: `g₀(T_{g₀}(g) u, v) = g(u, v)`. -/
@[simp]
theorem inner_relativeEndo_left (x : M) (u v : TangentSpace I x) :
    g₀.inner x (g₀.relativeEndo g x u) v = g.inner x u v := by
  rw [relativeEndo_def]
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g₀.toRiemannianMetric⟩
  change Inner.inner ℝ (Riemannian.Tensor.rieszDual (I := I) x (g.inner x u)) v = g.inner x u v
  exact Riemannian.Tensor.inner_rieszDual (I := I) (g.inner x u) v

/-- Right inner-product characterization: `g₀(u, T_{g₀}(g) v) = g(u, v)`. -/
@[simp]
theorem inner_relativeEndo_right (x : M) (u v : TangentSpace I x) :
    g₀.inner x u (g₀.relativeEndo g x v) = g.inner x u v := by
  rw [g₀.symm, inner_relativeEndo_left, g.symm]

/-- Uniqueness characterization of `g₀.relativeEndo g x u`. -/
theorem eq_relativeEndo_iff (x : M) {w u : TangentSpace I x} :
    w = g₀.relativeEndo g x u ↔ ∀ v, g₀.inner x w v = g.inner x u v := by
  refine ⟨fun h v ↦ h ▸ g₀.inner_relativeEndo_left g x u v, fun h ↦ ?_⟩
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g₀.toRiemannianMetric⟩
  exact ext_inner_right ℝ fun v ↦ by
    rw [inner_riemannianBundle, inner_riemannianBundle, h v, inner_relativeEndo_left]

/-- The relative endomorphism of a metric with respect to itself is the identity. -/
@[simp]
theorem relativeEndo_self (x : M) : g.relativeEndo g x = LinearMap.id := by
  ext u; symm; exact (g.eq_relativeEndo_iff g x).mpr fun _ ↦ rfl

/-- Symmetry of `g₀.relativeEndo g x` with respect to `g₀(x)`. -/
theorem relativeEndo_isSymmetric (x : M) :
    let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g₀.toRiemannianMetric⟩
    (g₀.relativeEndo g x).IsSymmetric := by
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g₀.toRiemannianMetric⟩
  change ∀ u v, Inner.inner ℝ (g₀.relativeEndo g x u) v = Inner.inner ℝ u (g₀.relativeEndo g x v)
  intro u v
  rw [inner_riemannianBundle, inner_riemannianBundle, inner_relativeEndo_left,
    inner_relativeEndo_right]

/-- Symmetry of the inverse relative endomorphism `g.relativeEndo g₀ x` for `g₀(x)`. -/
theorem relativeEndo_symm_isSymmetric (x : M) :
    let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g₀.toRiemannianMetric⟩
    (g.relativeEndo g₀ x).IsSymmetric := by
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g₀.toRiemannianMetric⟩
  change ∀ u v, Inner.inner ℝ (g.relativeEndo g₀ x u) v = Inner.inner ℝ u (g.relativeEndo g₀ x v)
  intro u v
  rw [inner_riemannianBundle, inner_riemannianBundle]
  calc g₀.inner x (g.relativeEndo g₀ x u) v
      = g₀.inner x v (g.relativeEndo g₀ x u) := g₀.symm x _ _
    _ = g.inner x (g.relativeEndo g₀ x v) (g.relativeEndo g₀ x u) :=
        (g.inner_relativeEndo_left g₀ x v _).symm
    _ = g.inner x (g.relativeEndo g₀ x u) (g.relativeEndo g₀ x v) := g.symm x _ _
    _ = g₀.inner x u (g.relativeEndo g₀ x v) := g.inner_relativeEndo_left g₀ x u _

/-- Strict positive definiteness of `g₀.relativeEndo g x` with respect to `g₀(x)`. -/
theorem inner_relativeEndo_pos (x : M) {v : TangentSpace I x} (hv : v ≠ 0) :
    0 < g₀.inner x (g₀.relativeEndo g x v) v := by
  rw [inner_relativeEndo_left]; exact g.pos x v hv

/-- Left inverse relation `T_g(g₀) ∘ T_{g₀}(g) = id`. -/
@[simp]
theorem relativeEndo_comp_symm (x : M) :
    g.relativeEndo g₀ x ∘ₗ g₀.relativeEndo g x = LinearMap.id := by
  ext u; rw [LinearMap.comp_apply, LinearMap.id_apply]; symm
  exact (g.eq_relativeEndo_iff g₀ x).mpr fun v ↦ (g₀.inner_relativeEndo_left g x u v).symm

/-- Right inverse relation `T_{g₀}(g) ∘ T_g(g₀) = id`. -/
theorem relativeEndo_symm_comp (x : M) :
    g₀.relativeEndo g x ∘ₗ g.relativeEndo g₀ x = LinearMap.id :=
  g.relativeEndo_comp_symm g₀ x

/-- Constant rescaling of the second metric scales `relativeEndo` by `c`. -/
theorem relativeEndo_rescale_const {c : ℝ} (hc : 0 < c) (x : M) :
    g₀.relativeEndo (g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc) x =
      c • g₀.relativeEndo g x := by
  ext u; rw [LinearMap.smul_apply]; symm
  refine (g₀.eq_relativeEndo_iff _ x).mpr fun v ↦ ?_
  rw [map_smul, smul_apply, smul_eq_mul, inner_relativeEndo_left, rescale_inner]

/-- Constant rescaling of the reference metric scales `relativeEndo` by `c⁻¹`. -/
theorem rescale_const_relativeEndo {c : ℝ} (hc : 0 < c) (x : M) :
    (g₀.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc).relativeEndo g x =
      c⁻¹ • g₀.relativeEndo g x := by
  ext u; rw [LinearMap.smul_apply]; symm
  refine ((g₀.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc).eq_relativeEndo_iff g x).mpr
    fun v ↦ ?_
  rw [rescale_inner, map_smul, smul_apply, smul_eq_mul, inner_relativeEndo_left, ← mul_assoc,
    mul_inv_cancel₀ hc.ne', one_mul]

private abbrev gramAt (h : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (α y : M) : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨h.toRiemannianMetric⟩
  Riemannian.Tensor.chartGramMatrix (I := I) α y

private abbrev invGramAt (h : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (α y : M) : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨h.toRiemannianMetric⟩
  Riemannian.Tensor.chartInvGramMatrix (I := I) α y

private lemma gramAt_apply (h : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (α y : M) (i j : Fin (Module.finrank ℝ E)) :
    gramAt h α y i j =
      h.inner y (Riemannian.Tensor.chartLocalFrame (I := I) α i y)
        (Riemannian.Tensor.chartLocalFrame (I := I) α j y) := by
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨h.toRiemannianMetric⟩
  exact Riemannian.Tensor.chartGramMatrix_apply (I := I) α y i j

private lemma invGramAt_eq_inv (h : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (α y : M) : invGramAt h α y = (gramAt h α y)⁻¹ := by
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨h.toRiemannianMetric⟩
  exact Riemannian.Tensor.chartInvGramMatrix_def (I := I) α y

private lemma posDef_gramAt (h : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (α : M) {y : M} (hy : y ∈ (chartAt H α).source) : (gramAt h α y).PosDef := by
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨h.toRiemannianMetric⟩
  exact Riemannian.Tensor.posDef_chartGramMatrix (I := I) α
    (by simpa only [TangentBundle.trivializationAt_baseSet] using hy)

private lemma toMatrix_relativeEndo_chartFrame (α : M) {y : M} (hy : y ∈ (chartAt H α).source) :
    let hy' : y ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
      simpa only [TangentBundle.trivializationAt_baseSet] using hy
    let b := (trivializationAt E (TangentSpace I) α).basisAt (Module.finBasis ℝ E) hy'
    LinearMap.toMatrix b b (g₀.relativeEndo g y) = invGramAt g₀ α y * gramAt g α y := by
  intro hy' b
  have hb (i : Fin (Module.finrank ℝ E)) :
      b i = Riemannian.Tensor.chartLocalFrame (I := I) α i y :=
    (Riemannian.Tensor.chartLocalFrame_apply_of_mem_chart_source (I := I) α hy i).symm
  have hmul : gramAt g₀ α y * LinearMap.toMatrix b b (g₀.relativeEndo g y) = gramAt g α y := by
    ext i j
    rw [Matrix.mul_apply, gramAt_apply g α y i j, ← hb i, ← hb j,
      ← g₀.inner_relativeEndo_right g y (b i) (b j)]
    conv_rhs => rw [← b.sum_repr (g₀.relativeEndo g y (b j))]
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_smul, smul_eq_mul, gramAt_apply g₀ α y i l, ← hb i, ← hb l, LinearMap.toMatrix_apply,
      mul_comm]
  have hinv : invGramAt g₀ α y * gramAt g₀ α y = 1 := by
    let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g₀.toRiemannianMetric⟩
    exact Riemannian.Tensor.chartInvGramMatrix_mul_chartGramMatrix (I := I) α hy
  calc LinearMap.toMatrix b b (g₀.relativeEndo g y)
      = (invGramAt g₀ α y * gramAt g₀ α y) * _ := by rw [hinv, Matrix.one_mul]
    _ = invGramAt g₀ α y * gramAt g α y := by rw [Matrix.mul_assoc, hmul]

/-- **Determinant–volume-ratio bridge:** `det(T_{g₀}(g)(x)) = (g₀.volumeRatio g x) ^ 2`. -/
theorem det_relativeEndo_eq_volumeRatio_sq (x : M) :
    (g₀.relativeEndo g x).det = (g₀.volumeRatio g x) ^ 2 := by
  have hx : x ∈ (chartAt H x).source := mem_chart_source H x
  have hx' : x ∈ (trivializationAt E (TangentSpace I) x).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hx
  let b := (trivializationAt E (TangentSpace I) x).basisAt (Module.finBasis ℝ E) hx'
  have hgram_eq (h : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x)) :
      gramAt h x x = Riemannian.Tensor.chartGramMatrix (I := I)
        (WithMetric.toWithMetric h x) (WithMetric.toWithMetric h x) := by
    ext i j
    rw [gramAt_apply, Riemannian.Tensor.chartGramMatrix_apply, WithMetric.inner_def,
      WithMetric.mfderiv_ofWithMetric_chartLocalFrame,
      WithMetric.mfderiv_ofWithMetric_chartLocalFrame]
  rw [← LinearMap.det_toMatrix b, toMatrix_relativeEndo_chartFrame g₀ g x hx, Matrix.det_mul,
    invGramAt_eq_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', hgram_eq g₀, hgram_eq g,
    volumeRatio_def, div_pow, TauCeti.chartVolumeDensity_sq, TauCeti.chartVolumeDensity_sq,
    div_eq_inv_mul]

end RelativeEndo

/-! ### 3. Hilbert–Schmidt norms of metrics, inverse metrics, differences, and determinants -/

section HilbertSchmidt
variable [FiniteDimensional ℝ E]
  (g₀ g g₁ g₂ : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))

/-- Pointwise Hilbert–Schmidt norm `|g|_{g₀}(x) = √(tr(T_{g₀}(g)²))`. -/
def metricNorm (x : M) : ℝ :=
  Real.sqrt (LinearMap.trace ℝ (TangentSpace I x) (g₀.relativeEndo g x ∘ₗ g₀.relativeEndo g x))

/-- Unfolding identity for `metricNorm`. -/
theorem metricNorm_def (x : M) :
    g₀.metricNorm g x =
      Real.sqrt (LinearMap.trace ℝ (TangentSpace I x)
        (g₀.relativeEndo g x ∘ₗ g₀.relativeEndo g x)) := by rw [metricNorm]

/-- Pointwise Hilbert–Schmidt norm of the inverse metric `|g⁻¹|_{g₀}(x)`. -/
def invMetricNorm (x : M) : ℝ :=
  Real.sqrt (LinearMap.trace ℝ (TangentSpace I x) (g.relativeEndo g₀ x ∘ₗ g.relativeEndo g₀ x))

/-- Unfolding identity for `invMetricNorm`. -/
theorem invMetricNorm_def (x : M) :
    g₀.invMetricNorm g x =
      Real.sqrt (LinearMap.trace ℝ (TangentSpace I x)
        (g.relativeEndo g₀ x ∘ₗ g.relativeEndo g₀ x)) := by rw [invMetricNorm]

/-- Pointwise Hilbert–Schmidt norm of a metric difference `|g₁ - g₂|_{g₀}(x)`. -/
def metricDiffNorm (x : M) : ℝ :=
  Real.sqrt (LinearMap.trace ℝ (TangentSpace I x)
    ((g₀.relativeEndo g₁ x - g₀.relativeEndo g₂ x) ∘ₗ
      (g₀.relativeEndo g₁ x - g₀.relativeEndo g₂ x)))

/-- Unfolding identity for `metricDiffNorm`. -/
theorem metricDiffNorm_def (x : M) :
    g₀.metricDiffNorm g₁ g₂ x =
      Real.sqrt (LinearMap.trace ℝ (TangentSpace I x)
        ((g₀.relativeEndo g₁ x - g₀.relativeEndo g₂ x) ∘ₗ
          (g₀.relativeEndo g₁ x - g₀.relativeEndo g₂ x))) := by rw [metricDiffNorm]

/-- Pointwise Hilbert–Schmidt norm of an inverse-metric difference `|g₁⁻¹ - g₂⁻¹|_{g₀}(x)`. -/
def invMetricDiffNorm (x : M) : ℝ :=
  Real.sqrt (LinearMap.trace ℝ (TangentSpace I x)
    ((g₁.relativeEndo g₀ x - g₂.relativeEndo g₀ x) ∘ₗ
      (g₁.relativeEndo g₀ x - g₂.relativeEndo g₀ x)))

/-- Unfolding identity for `invMetricDiffNorm`. -/
theorem invMetricDiffNorm_def (x : M) :
    g₀.invMetricDiffNorm g₁ g₂ x =
      Real.sqrt (LinearMap.trace ℝ (TangentSpace I x)
        ((g₁.relativeEndo g₀ x - g₂.relativeEndo g₀ x) ∘ₗ
          (g₁.relativeEndo g₀ x - g₂.relativeEndo g₀ x))) := by rw [invMetricDiffNorm]

/-- Relative metric determinant `det_{g₀}(g)(x) = det(T_{g₀}(g)(x))`. -/
def metricDet (x : M) : ℝ := (g₀.relativeEndo g x).det

/-- Unfolding identity for `metricDet`. -/
theorem metricDet_def (x : M) : g₀.metricDet g x = (g₀.relativeEndo g x).det := by rw [metricDet]

/-- Inverse relative metric determinant `det_{g₀}(g⁻¹)(x) = det(T_{g₀}(g)(x))⁻¹`. -/
def invMetricDet (x : M) : ℝ := ((g₀.relativeEndo g x).det)⁻¹

/-- Unfolding identity for `invMetricDet`. -/
theorem invMetricDet_def (x : M) : g₀.invMetricDet g x = ((g₀.relativeEndo g x).det)⁻¹ := by
  rw [invMetricDet]

/-- Nonnegativity of `metricNorm`. -/
theorem metricNorm_nonneg (x : M) : 0 ≤ g₀.metricNorm g x := Real.sqrt_nonneg _

/-- Nonnegativity of `invMetricNorm`. -/
theorem invMetricNorm_nonneg (x : M) : 0 ≤ g₀.invMetricNorm g x := Real.sqrt_nonneg _

/-- Nonnegativity of `metricDiffNorm`. -/
theorem metricDiffNorm_nonneg (x : M) : 0 ≤ g₀.metricDiffNorm g₁ g₂ x := Real.sqrt_nonneg _

/-- Nonnegativity of `invMetricDiffNorm`. -/
theorem invMetricDiffNorm_nonneg (x : M) : 0 ≤ g₀.invMetricDiffNorm g₁ g₂ x := Real.sqrt_nonneg _

/-- `metricDet` equals `(volumeRatio) ^ 2`. -/
theorem metricDet_eq_volumeRatio_sq (x : M) : g₀.metricDet g x = (g₀.volumeRatio g x) ^ 2 :=
  g₀.det_relativeEndo_eq_volumeRatio_sq g x

/-- `invMetricDet` equals `(volumeRatio)⁻¹ ^ 2`. -/
theorem invMetricDet_eq_inv_volumeRatio_sq (x : M) :
    g₀.invMetricDet g x = (g₀.volumeRatio g x)⁻¹ ^ 2 := by
  rw [invMetricDet_def, det_relativeEndo_eq_volumeRatio_sq, inv_pow]

/-- Strict positivity of `metricDet`. -/
theorem metricDet_pos (x : M) : 0 < g₀.metricDet g x := by
  rw [metricDet_eq_volumeRatio_sq]; exact sq_pos_of_pos (g₀.volumeRatio_pos g x)

/-- Strict positivity of `invMetricDet`. -/
theorem invMetricDet_pos (x : M) : 0 < g₀.invMetricDet g x := by
  rw [invMetricDet_def]; exact inv_pos.mpr (g₀.metricDet_pos g x)

/-- Symmetry `g₀.invMetricDet g x = g.metricDet g₀ x`. -/
theorem invMetricDet_eq_metricDet_symm (x : M) : g₀.invMetricDet g x = g.metricDet g₀ x := by
  rw [invMetricDet_eq_inv_volumeRatio_sq, metricDet_eq_volumeRatio_sq, volumeRatio_symm, inv_inv]

/-- **Inverse–direct Hilbert–Schmidt duality:** `|g⁻¹|_{g₀} = |g₀|_g`. -/
theorem invMetricNorm_eq_metricNorm_symm (x : M) : g₀.invMetricNorm g x = g.metricNorm g₀ x := by
  rw [invMetricNorm_def, metricNorm_def]

/-- **Inverse–direct difference duality:** `|g⁻¹ - g₀⁻¹|_g = |g - g₀|_{g₀}`. -/
theorem invMetricDiffNorm_symm (x : M) :
    g.invMetricDiffNorm g g₀ x = g₀.metricDiffNorm g g₀ x := by
  rw [invMetricDiffNorm_def, metricDiffNorm_def, relativeEndo_self, relativeEndo_self]
  have h : (LinearMap.id - g₀.relativeEndo g x) ∘ₗ (LinearMap.id - g₀.relativeEndo g x) =
      (g₀.relativeEndo g x - LinearMap.id) ∘ₗ (g₀.relativeEndo g x - LinearMap.id) := by
    rw [← neg_sub (g₀.relativeEndo g x), LinearMap.neg_comp, LinearMap.comp_neg, neg_neg]
  rw [h]

/-- Constant rescaling formula for `metricNorm`. -/
theorem metricNorm_rescale_const {c : ℝ} (hc : 0 < c) (x : M) :
    g₀.metricNorm (g₀.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc) x =
      c * Real.sqrt (Module.finrank ℝ E) := by
  rw [metricNorm_def, relativeEndo_rescale_const, relativeEndo_self, LinearMap.smul_comp,
    LinearMap.comp_smul, smul_smul, LinearMap.id_comp, map_smul, smul_eq_mul, LinearMap.trace_id]
  have hrank : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := rfl
  rw [hrank, ← sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]

/-- Constant rescaling formula for `invMetricNorm`. -/
theorem invMetricNorm_rescale_const {c : ℝ} (hc : 0 < c) (x : M) :
    g₀.invMetricNorm (g₀.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc) x =
      c⁻¹ * Real.sqrt (Module.finrank ℝ E) := by
  rw [invMetricNorm_def, rescale_const_relativeEndo, relativeEndo_self, LinearMap.smul_comp,
    LinearMap.comp_smul, smul_smul, LinearMap.id_comp, map_smul, smul_eq_mul, LinearMap.trace_id]
  have hrank : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := rfl
  rw [hrank, ← sq, Real.sqrt_mul (sq_nonneg c⁻¹), Real.sqrt_sq (inv_nonneg.mpr hc.le)]

/-- Constant rescaling formula for `metricDet`. -/
theorem metricDet_rescale_const {c : ℝ} (hc : 0 < c) (x : M) :
    g₀.metricDet (g₀.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc) x =
      c ^ Module.finrank ℝ E := by
  rw [metricDet_def, relativeEndo_rescale_const, relativeEndo_self, LinearMap.det_smul,
    LinearMap.det_id, mul_one]; rfl

/-- Constant rescaling formula for `volumeRatio`. -/
theorem volumeRatio_rescale_const {c : ℝ} (hc : 0 < c) (x : M) :
    g₀.volumeRatio (g₀.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc) x =
      (Real.sqrt c) ^ Module.finrank ℝ E := by
  have hsq : (g₀.volumeRatio (g₀.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc) x) ^ 2 =
      ((Real.sqrt c) ^ Module.finrank ℝ E) ^ 2 := by
    rw [← metricDet_eq_volumeRatio_sq, metricDet_rescale_const, ← pow_mul, mul_comm, pow_mul,
      Real.sq_sqrt hc.le]
  have h1 := g₀.volumeRatio_nonneg (g₀.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc) x
  have h2 : 0 ≤ (Real.sqrt c) ^ Module.finrank ℝ E := pow_nonneg (Real.sqrt_nonneg c) _
  nlinarith [sq_nonneg (g₀.volumeRatio (g₀.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc) x -
    (Real.sqrt c) ^ Module.finrank ℝ E)]

omit [FiniteDimensional ℝ E] in
private lemma continuousOn_sum_finset {ι : Type*} (s : Finset ι) (F : ι → M → ℝ) (U : Set M)
    (hF : ∀ i ∈ s, ContinuousOn (F i) U) : ContinuousOn (fun y ↦ ∑ i ∈ s, F i y) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_gramAt (α : M) :
    ContinuousOn (gramAt g α) (chartAt H α).source := by
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
  have _ : IsManifold I ((0 : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I 1 M)
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) :=
    ⟨(g.ofLE (zero_le : 0 ≤ k)).toRiemannianMetric⟩
  have _ : IsContMDiffRiemannianBundle I 0 E (fun z : M ↦ TangentSpace I z) :=
    Bundle.instIsContMDiffRiemannianBundle (g.ofLE (zero_le : 0 ≤ k))
  have hcm := Riemannian.Tensor.contMDiffOn_chartGramMatrix_entry (I := I) (n := 0) α i j
  rw [TangentBundle.trivializationAt_baseSet] at hcm
  exact hcm.continuousOn.congr fun y _ ↦ by
    dsimp only
    rw [gramAt_apply, Riemannian.Tensor.chartGramMatrix_apply, inner_riemannianBundle, ofLE_inner]

private lemma continuousOn_invGramAt (α : M) :
    ContinuousOn (invGramAt g α) (chartAt H α).source := by
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
  have _ : IsManifold I ((0 : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I 1 M)
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) :=
    ⟨(g.ofLE (zero_le : 0 ≤ k)).toRiemannianMetric⟩
  have _ : IsContMDiffRiemannianBundle I 0 E (fun z : M ↦ TangentSpace I z) :=
    Bundle.instIsContMDiffRiemannianBundle (g.ofLE (zero_le : 0 ≤ k))
  have hcm := Riemannian.Tensor.contMDiffOn_chartInvGramMatrix_entry (I := I) (n := 0) α i j
  rw [TangentBundle.trivializationAt_baseSet] at hcm
  refine hcm.continuousOn.congr fun y _ ↦ ?_
  have hG : gramAt g α y = Riemannian.Tensor.chartGramMatrix (I := I) α y := by
    ext a b
    rw [gramAt_apply, Riemannian.Tensor.chartGramMatrix_apply, inner_riemannianBundle, ofLE_inner]
  dsimp only
  rw [invGramAt_eq_inv, Riemannian.Tensor.chartInvGramMatrix_def, hG]

private lemma continuousOn_relMat_entry (α : M) (i j : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun y ↦ (invGramAt g₀ α y * gramAt g α y) i j) (chartAt H α).source := by
  simp only [Matrix.mul_apply]
  exact continuousOn_sum_finset _ _ _ fun l _ ↦
    ((continuous_apply l).comp_continuousOn ((continuous_apply i).comp_continuousOn
      (continuousOn_invGramAt g₀ α))).mul
    ((continuous_apply j).comp_continuousOn ((continuous_apply l).comp_continuousOn
      (continuousOn_gramAt g α)))

omit [FiniteDimensional ℝ E] in
private lemma continuous_sqrt_trace_sq_of_chartMatrix (f : M → ℝ)
    (hf : ∀ α : M, ∃ A : M → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ,
      (∀ i j, ContinuousOn (fun y ↦ A y i j) (chartAt H α).source) ∧
      ∀ y ∈ (chartAt H α).source, f y = Real.sqrt (Matrix.trace (A y * A y))) :
    Continuous f := by
  refine continuous_iff_continuousAt.mpr fun α ↦ ?_
  obtain ⟨A, hA, heq⟩ := hf α
  have htr : ContinuousOn (fun y ↦ Real.sqrt (Matrix.trace (A y * A y))) (chartAt H α).source := by
    refine ContinuousOn.sqrt ?_
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact continuousOn_sum_finset _ _ _ fun i _ ↦
      continuousOn_sum_finset _ _ _ fun j _ ↦ (hA i j).mul (hA j i)
  exact (htr.congr heq).continuousAt ((chartAt H α).open_source.mem_nhds (mem_chart_source H α))

/-- Continuity of `g₀.metricNorm g` for any smoothness `k : ℕ∞ω` (including `k = 0`). -/
theorem continuous_metricNorm : Continuous (g₀.metricNorm g) := by
  refine continuous_sqrt_trace_sq_of_chartMatrix (g₀.metricNorm g) fun α ↦
    ⟨fun y ↦ invGramAt g₀ α y * gramAt g α y, continuousOn_relMat_entry g₀ g α, fun y hy ↦ ?_⟩
  have hy' : y ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hy
  let b := (trivializationAt E (TangentSpace I) α).basisAt (Module.finBasis ℝ E) hy'
  rw [metricNorm_def, LinearMap.trace_eq_matrix_trace ℝ b, LinearMap.toMatrix_comp b b b,
    toMatrix_relativeEndo_chartFrame g₀ g α hy]

/-- Continuity of `g₀.invMetricNorm g` for any smoothness `k : ℕ∞ω`. -/
theorem continuous_invMetricNorm : Continuous (g₀.invMetricNorm g) :=
  (g.continuous_metricNorm g₀).congr fun x ↦ (g₀.invMetricNorm_eq_metricNorm_symm g x).symm

/-- Continuity of `g₀.metricDiffNorm g₁ g₂` for any smoothness `k : ℕ∞ω`. -/
theorem continuous_metricDiffNorm : Continuous (g₀.metricDiffNorm g₁ g₂) := by
  refine continuous_sqrt_trace_sq_of_chartMatrix (g₀.metricDiffNorm g₁ g₂) fun α ↦
    ⟨fun y ↦ invGramAt g₀ α y * gramAt g₁ α y - invGramAt g₀ α y * gramAt g₂ α y,
      fun i j ↦ (continuousOn_relMat_entry g₀ g₁ α i j).sub (continuousOn_relMat_entry g₀ g₂ α i j),
      fun y hy ↦ ?_⟩
  have hy' : y ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hy
  let b := (trivializationAt E (TangentSpace I) α).basisAt (Module.finBasis ℝ E) hy'
  rw [metricDiffNorm_def, LinearMap.trace_eq_matrix_trace ℝ b, LinearMap.toMatrix_comp b b b,
    map_sub, toMatrix_relativeEndo_chartFrame g₀ g₁ α hy,
    toMatrix_relativeEndo_chartFrame g₀ g₂ α hy]

/-- Continuity of `g₀.invMetricDiffNorm g₁ g₂` for any smoothness `k : ℕ∞ω`. -/
theorem continuous_invMetricDiffNorm : Continuous (g₀.invMetricDiffNorm g₁ g₂) := by
  refine continuous_sqrt_trace_sq_of_chartMatrix (g₀.invMetricDiffNorm g₁ g₂) fun α ↦
    ⟨fun y ↦ invGramAt g₁ α y * gramAt g₀ α y - invGramAt g₂ α y * gramAt g₀ α y,
      fun i j ↦ (continuousOn_relMat_entry g₁ g₀ α i j).sub (continuousOn_relMat_entry g₂ g₀ α i j),
      fun y hy ↦ ?_⟩
  have hy' : y ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hy
  let b := (trivializationAt E (TangentSpace I) α).basisAt (Module.finBasis ℝ E) hy'
  rw [invMetricDiffNorm_def, LinearMap.trace_eq_matrix_trace ℝ b, LinearMap.toMatrix_comp b b b,
    map_sub, toMatrix_relativeEndo_chartFrame g₁ g₀ α hy,
    toMatrix_relativeEndo_chartFrame g₂ g₀ α hy]

/-- Continuity of `g₀.metricDet g` for any smoothness `k : ℕ∞ω`. -/
theorem continuous_metricDet : Continuous (g₀.metricDet g) :=
  ((g₀.continuous_volumeRatio g).pow 2).congr fun x ↦ (g₀.metricDet_eq_volumeRatio_sq g x).symm

/-- Continuity of `g₀.invMetricDet g` for any smoothness `k : ℕ∞ω`. -/
theorem continuous_invMetricDet : Continuous (g₀.invMetricDet g) :=
  ((g₀.continuous_metricDet g).inv₀ fun x ↦ (g₀.metricDet_pos g x).ne').congr fun x ↦
    (g₀.invMetricDet_def g x).symm

end HilbertSchmidt

/-! ### 4. Simultaneous diagonalization and ordered positive eigenvalues -/

section Spectral
variable [FiniteDimensional ℝ E]
  (g₀ g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))

/-- Ordered positive relative eigenvalues `0 < λ₀ ≤ ⋯ ≤ λ_{n-1}` of `g` with respect to `g₀` at
`x`, defined as square roots of the increasing-order eigenvalues of `g₀.relativeEndo g x`. -/
def relativeEigenvalues (x : M) (i : Fin (Module.finrank ℝ E)) : ℝ :=
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g₀.toRiemannianMetric⟩
  Real.sqrt ((g₀.relativeEndo_isSymmetric g x).eigenvalues
    (rfl : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E) i.rev)

/-- Unfolding identity for `relativeEigenvalues`. -/
theorem relativeEigenvalues_def (x : M) (i : Fin (Module.finrank ℝ E)) :
    g₀.relativeEigenvalues g x i =
      (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g₀.toRiemannianMetric⟩
      Real.sqrt ((g₀.relativeEndo_isSymmetric g x).eigenvalues
        (rfl : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E) i.rev)) := by
  rw [relativeEigenvalues]

private lemma sq_relativeEigenvalues (x : M) (i : Fin (Module.finrank ℝ E)) :
    (g₀.relativeEigenvalues g x i) ^ 2 =
      (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g₀.toRiemannianMetric⟩
      (g₀.relativeEndo_isSymmetric g x).eigenvalues
        (rfl : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E) i.rev) := by
  rw [relativeEigenvalues_def]
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g₀.toRiemannianMetric⟩
  exact Real.sq_sqrt (eigenvalue_pos_of_pos
    ((g₀.relativeEndo_isSymmetric g x).hasEigenvalue_eigenvalues _ i.rev) fun v hv ↦ by
      simpa [inner_riemannianBundle] using g₀.inner_relativeEndo_pos g x hv).le

/-- Strict positivity of every relative eigenvalue. -/
theorem relativeEigenvalues_pos (x : M) (i : Fin (Module.finrank ℝ E)) :
    0 < g₀.relativeEigenvalues g x i := by
  rw [relativeEigenvalues_def]
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g₀.toRiemannianMetric⟩
  exact Real.sqrt_pos.mpr (eigenvalue_pos_of_pos
    ((g₀.relativeEndo_isSymmetric g x).hasEigenvalue_eigenvalues _ i.rev) fun v hv ↦ by
      simpa [inner_riemannianBundle] using g₀.inner_relativeEndo_pos g x hv)

/-- Monotonicity (`λ₀ ≤ ⋯ ≤ λ_{n-1}`) of `g₀.relativeEigenvalues g x`. -/
theorem monotone_relativeEigenvalues (x : M) : Monotone (g₀.relativeEigenvalues g x) := by
  intro i j hij
  rw [relativeEigenvalues_def, relativeEigenvalues_def]
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g₀.toRiemannianMetric⟩
  exact Real.sqrt_le_sqrt ((g₀.relativeEndo_isSymmetric g x).eigenvalues_antitone _
    (Fin.rev_le_rev.mpr hij))

private lemma cotangentNorm_eq_sqrt_sum_orthonormal (x : M)
    (e : let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
      OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
    (α : TangentSpace I x →L[ℝ] ℝ) :
    g.cotangentNorm x α = Real.sqrt (∑ i, (α (e i)) ^ 2) := by
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  rw [cotangentNorm_eq_norm_rieszDual]
  set v := Riemannian.Tensor.rieszDual (I := I) x α
  have hsq : ‖v‖ ^ 2 = ∑ i, (α (e i)) ^ 2 := by
    rw [← e.sum_sq_norm_inner_right v]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Real.norm_eq_abs, sq_abs, real_inner_comm, Riemannian.Tensor.inner_rieszDual]
  rw [← hsq, Real.sqrt_sq (norm_nonneg v)]

omit [FiniteDimensional ℝ E] in
private lemma trace_sq_of_orthonormalEigenbasis (x : M)
    (A : TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    (b : let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g₀.toRiemannianMetric⟩
      OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
    (μ : Fin (Module.finrank ℝ E) → ℝ) (hA : ∀ i, A (b i) = μ i • b i) :
    LinearMap.trace ℝ (TangentSpace I x) (A ∘ₗ A) = ∑ i, (μ i) ^ 2 := by
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g₀.toRiemannianMetric⟩
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply,
    OrthonormalBasis.coe_toBasis, hA, map_smul, hA, smul_smul, map_smul, smul_apply,
    smul_eq_mul, OrthonormalBasis.coe_toBasis_repr_apply, b.repr_self]
  simp [sq]

private lemma exists_orthonormalBasis_relativeEigenvalues (x : M) :
    ∃ b : (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g₀.toRiemannianMetric⟩
      OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x)),
      (∀ i j, g₀.inner x (b i) (b j) = if i = j then 1 else 0) ∧
      (∀ i j, g.inner x (b i) (b j) =
        if i = j then (g₀.relativeEigenvalues g x i) ^ 2 else 0) ∧
      (∀ i, g₀.relativeEndo g x (b i) = (g₀.relativeEigenvalues g x i) ^ 2 • b i) ∧
      (∀ i, g.relativeEndo g₀ x (b i) = (g₀.relativeEigenvalues g x i)⁻¹ ^ 2 • b i) ∧
      (∀ α : TangentSpace I x →L[ℝ] ℝ,
        g.cotangentNorm x α =
          Real.sqrt (∑ i, (g₀.relativeEigenvalues g x i)⁻¹ ^ 2 * (α (b i)) ^ 2)) ∧
      (∀ α : TangentSpace I x →L[ℝ] ℝ,
        g₀.cotangentNorm x α = Real.sqrt (∑ i, (α (b i)) ^ 2)) := by
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g₀.toRiemannianMetric⟩
  have hn : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := rfl
  have hT := g₀.relativeEndo_isSymmetric g x
  let b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
    (hT.eigenvectorBasis hn).reindex (Fin.revPerm (n := Module.finrank ℝ E))
  have hev (i : Fin (Module.finrank ℝ E)) :
      g₀.relativeEndo g x (b i) = (g₀.relativeEigenvalues g x i) ^ 2 • b i := by
    dsimp only [b]
    rw [OrthonormalBasis.reindex_apply, Fin.revPerm_symm, Fin.revPerm_apply,
      hT.apply_eigenvectorBasis hn i.rev, sq_relativeEigenvalues]
    rfl
  refine ⟨b, ?_, ?_, hev, ?_, ?_, fun α ↦ cotangentNorm_eq_sqrt_sum_orthonormal g₀ x b α⟩
  · intro i j; rw [← inner_riemannianBundle]; exact orthonormal_iff_ite.mp b.orthonormal i j
  · intro i j
    rw [← inner_relativeEndo_left, hev, ← inner_riemannianBundle, real_inner_smul_left,
      orthonormal_iff_ite.mp b.orthonormal i j]
    split_ifs <;> ring
  · intro i
    have hlam : g₀.relativeEigenvalues g x i ≠ 0 := (g₀.relativeEigenvalues_pos g x i).ne'
    have hcomp := LinearMap.congr_fun (g₀.relativeEndo_comp_symm g x) (b i)
    rw [LinearMap.comp_apply, LinearMap.id_apply, hev, map_smul] at hcomp
    have hinv := congrArg (((g₀.relativeEigenvalues g x i) ^ 2)⁻¹ • ·) hcomp
    rwa [smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hlam), one_smul, ← inv_pow] at hinv
  · intro α
    have hg_orth (i j : Fin (Module.finrank ℝ E)) :
        g.inner x ((g₀.relativeEigenvalues g x i)⁻¹ • b i)
          ((g₀.relativeEigenvalues g x j)⁻¹ • b j) = if i = j then 1 else 0 := by
      have hlam : g₀.relativeEigenvalues g x i ≠ 0 := (g₀.relativeEigenvalues_pos g x i).ne'
      simp only [map_smul, smul_apply, smul_eq_mul]
      rw [← inner_relativeEndo_left, hev, ← inner_riemannianBundle, real_inner_smul_left,
        orthonormal_iff_ite.mp b.orthonormal i j]
      split_ifs with hij
      · subst hij; field_simp
      · simp
    let b1 : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
      b.toBasis.unitsSMul fun i ↦ Units.mk0 (g₀.relativeEigenvalues g x i)⁻¹
        (inv_ne_zero (g₀.relativeEigenvalues_pos g x i).ne')
    let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
    have hon : Orthonormal ℝ b1 := orthonormal_iff_ite.mpr fun i j ↦ by
      simpa only [b1, Module.Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0,
        OrthonormalBasis.coe_toBasis, inner_riemannianBundle] using hg_orth i j
    rw [cotangentNorm_eq_sqrt_sum_orthonormal g x (b1.toOrthonormalBasis hon) α]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [b1, Module.Basis.coe_toOrthonormalBasis, Module.Basis.unitsSMul_apply,
      Units.smul_def, Units.val_mk0, OrthonormalBasis.coe_toBasis, map_smul, smul_eq_mul, mul_pow]

/-- Spectral formula for `metricNorm`: `|g|_{g₀} = √(∑ i, λᵢ⁴)`. -/
theorem metricNorm_eq_sqrt_sum_rpow_four (x : M) :
    g₀.metricNorm g x = Real.sqrt (∑ i, (g₀.relativeEigenvalues g x i) ^ 4) := by
  obtain ⟨b, _, _, hT, _, _, _⟩ := exists_orthonormalBasis_relativeEigenvalues g₀ g x
  rw [metricNorm_def, trace_sq_of_orthonormalEigenbasis g₀ x _ b _ hT]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Spectral formula for `invMetricNorm`: `|g⁻¹|_{g₀} = √(∑ i, (λᵢ⁻¹)⁴)`. -/
theorem invMetricNorm_eq_sqrt_sum_inv_rpow_four (x : M) :
    g₀.invMetricNorm g x = Real.sqrt (∑ i, (g₀.relativeEigenvalues g x i)⁻¹ ^ 4) := by
  obtain ⟨b, _, _, _, hTinv, _, _⟩ := exists_orthonormalBasis_relativeEigenvalues g₀ g x
  rw [invMetricNorm_def, trace_sq_of_orthonormalEigenbasis g₀ x _ b _ hTinv]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Spectral product formula for `metricDet`: `det_{g₀}(g) = ∏ i, λᵢ²`. -/
theorem metricDet_eq_prod_relativeEigenvalues_sq (x : M) :
    g₀.metricDet g x = ∏ i, (g₀.relativeEigenvalues g x i) ^ 2 := by
  rw [metricDet_def]
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g₀.toRiemannianMetric⟩
  have hdet := (g₀.relativeEndo_isSymmetric g x).det_eq_prod_eigenvalues (n := Module.finrank ℝ E)
    (rfl : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E)
  rw [hdet, ← Equiv.prod_comp (Fin.revPerm (n := Module.finrank ℝ E))]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [Fin.revPerm_apply]; exact (sq_relativeEigenvalues g₀ g x i).symm

/-- Spectral product formula for `invMetricDet`: `det_{g₀}(g⁻¹) = ∏ i, (λᵢ⁻¹)²`. -/
theorem invMetricDet_eq_prod_inv_relativeEigenvalues_sq (x : M) :
    g₀.invMetricDet g x = ∏ i, (g₀.relativeEigenvalues g x i)⁻¹ ^ 2 := by
  rw [invMetricDet_def, ← metricDet_def, metricDet_eq_prod_relativeEigenvalues_sq,
    ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun _ _ ↦ by rw [inv_pow]

/-- Spectral product formula for `volumeRatio`: `g₀.volumeRatio g x = ∏ i, λᵢ`. -/
theorem volumeRatio_eq_prod_relativeEigenvalues (x : M) :
    g₀.volumeRatio g x = ∏ i, g₀.relativeEigenvalues g x i := by
  have hsq : (g₀.volumeRatio g x) ^ 2 = (∏ i, g₀.relativeEigenvalues g x i) ^ 2 := by
    rw [← metricDet_eq_volumeRatio_sq, metricDet_eq_prod_relativeEigenvalues_sq, Finset.prod_pow]
  have h1 := g₀.volumeRatio_nonneg g x
  have h2 : 0 ≤ ∏ i, g₀.relativeEigenvalues g x i :=
    Finset.prod_nonneg fun i _ ↦ (g₀.relativeEigenvalues_pos g x i).le
  nlinarith [sq_nonneg (g₀.volumeRatio g x - ∏ i, g₀.relativeEigenvalues g x i)]

/-- Spectral formula for `g₀.invMetricDiffNorm g g₀ x = √(∑ i, ((λᵢ⁻¹)² - 1)²)`. -/
theorem invMetricDiffNorm_self_eq (x : M) :
    g₀.invMetricDiffNorm g g₀ x =
      Real.sqrt (∑ i, ((g₀.relativeEigenvalues g x i)⁻¹ ^ 2 - 1) ^ 2) := by
  obtain ⟨b, _, _, _, hTinv, _, _⟩ := exists_orthonormalBasis_relativeEigenvalues g₀ g x
  rw [invMetricDiffNorm_def, relativeEndo_self]
  exact congrArg Real.sqrt (trace_sq_of_orthonormalEigenbasis g₀ x
    (g.relativeEndo g₀ x - LinearMap.id) b _ fun i ↦ by
      rw [LinearMap.sub_apply, hTinv i, LinearMap.id_apply, sub_smul, one_smul])

/-- Spectral formula for `g₀.metricDiffNorm g g₀ x = √(∑ i, (λᵢ² - 1)²)`. -/
theorem metricDiffNorm_self_eq (x : M) :
    g₀.metricDiffNorm g g₀ x =
      Real.sqrt (∑ i, ((g₀.relativeEigenvalues g x i) ^ 2 - 1) ^ 2) := by
  obtain ⟨b, _, _, hT, _, _, _⟩ := exists_orthonormalBasis_relativeEigenvalues g₀ g x
  rw [metricDiffNorm_def, relativeEndo_self]
  exact congrArg Real.sqrt (trace_sq_of_orthonormalEigenbasis g₀ x
    (g₀.relativeEndo g x - LinearMap.id) b _ fun i ↦ by
      rw [LinearMap.sub_apply, hT i, LinearMap.id_apply, sub_smul, one_smul])

/-- **Simultaneous diagonalization of two Riemannian metrics at a point.** -/
theorem exists_orthonormalBasis_diagonalize (x : M) :
    ∃ (e : Fin (Module.finrank ℝ E) → TangentSpace I x) (lam : Fin (Module.finrank ℝ E) → ℝ),
      (∀ i, 0 < lam i) ∧ Monotone lam ∧
      (∀ i j, g₀.inner x (e i) (e j) = if i = j then 1 else 0) ∧
      (∀ i j, g.inner x (e i) (e j) = if i = j then (lam i) ^ 2 else 0) ∧
      g₀.metricNorm g x = Real.sqrt (∑ i, (lam i) ^ 4) ∧
      g₀.invMetricNorm g x = Real.sqrt (∑ i, (lam i)⁻¹ ^ 4) ∧
      g₀.metricDet g x = ∏ i, (lam i) ^ 2 ∧
      g₀.invMetricDet g x = ∏ i, (lam i)⁻¹ ^ 2 ∧
      g₀.volumeRatio g x = ∏ i, lam i ∧
      g₀.invMetricDiffNorm g g₀ x = Real.sqrt (∑ i, ((lam i)⁻¹ ^ 2 - 1) ^ 2) ∧
      g₀.metricDiffNorm g g₀ x = Real.sqrt (∑ i, ((lam i) ^ 2 - 1) ^ 2) ∧
      (∀ α : TangentSpace I x →L[ℝ] ℝ,
        g.cotangentNorm x α = Real.sqrt (∑ i, (lam i)⁻¹ ^ 2 * (α (e i)) ^ 2)) ∧
      (∀ α : TangentSpace I x →L[ℝ] ℝ,
        g₀.cotangentNorm x α = Real.sqrt (∑ i, (α (e i)) ^ 2)) := by
  obtain ⟨b, he₀, he, _, _, hcot, hcot₀⟩ := exists_orthonormalBasis_relativeEigenvalues g₀ g x
  exact ⟨fun i ↦ b i, g₀.relativeEigenvalues g x, g₀.relativeEigenvalues_pos g x,
    g₀.monotone_relativeEigenvalues g x, he₀, he, g₀.metricNorm_eq_sqrt_sum_rpow_four g x,
    g₀.invMetricNorm_eq_sqrt_sum_inv_rpow_four g x,
    g₀.metricDet_eq_prod_relativeEigenvalues_sq g x,
    g₀.invMetricDet_eq_prod_inv_relativeEigenvalues_sq g x,
    g₀.volumeRatio_eq_prod_relativeEigenvalues g x, g₀.invMetricDiffNorm_self_eq g x,
    g₀.metricDiffNorm_self_eq g x, hcot, hcot₀⟩

/-- Constant rescaling formula for `relativeEigenvalues`. -/
theorem relativeEigenvalues_rescale_const {c : ℝ} (hc : 0 < c) (x : M)
    (i : Fin (Module.finrank ℝ E)) :
    g₀.relativeEigenvalues (g₀.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc) x i =
      Real.sqrt c := by
  have hsq : (g₀.relativeEigenvalues
      (g₀.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc) x i) ^ 2 = c := by
    rw [sq_relativeEigenvalues]
    let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g₀.toRiemannianMetric⟩
    have hn : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := rfl
    set hT := g₀.relativeEndo_isSymmetric (g₀.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc) x
    have hv := hT.hasEigenvector_eigenvectorBasis hn i.rev
    have happ := hT.apply_eigenvectorBasis hn i.rev
    have hact := LinearMap.congr_fun (g₀.relativeEndo_rescale_const g₀ hc x)
      (hT.eigenvectorBasis hn i.rev)
    rw [relativeEndo_self, LinearMap.smul_apply, LinearMap.id_apply] at hact
    rw [hact] at happ
    have hsub : (c - hT.eigenvalues hn i.rev) • hT.eigenvectorBasis hn i.rev = 0 := by
      rw [sub_smul, happ]; exact sub_self _
    have hzero : c - hT.eigenvalues hn i.rev = 0 := (smul_eq_zero.mp hsub).resolve_right hv.2
    exact (sub_eq_zero.mp hzero).symm
  rw [← Real.sqrt_sq (g₀.relativeEigenvalues_pos _ x i).le, hsq]

/-- **Pointwise `L^p` gradient-norm perturbation bound** (eigenvector-choice free). -/
theorem abs_rpow_volumeRatio_mul_cotangentNorm_sub_le (x : M) (α : TangentSpace I x →L[ℝ] ℝ)
    {p : ℝ} (hp : 0 < p) :
    |((g₀.volumeRatio g x) ^ (1 / p)) * g.cotangentNorm x α - g₀.cotangentNorm x α| ^ p ≤
      (g₀.cotangentNorm x α) ^ p *
        ∑ i, |((g₀.relativeEigenvalues g x i)⁻¹ * (g₀.volumeRatio g x) ^ (1 / p)) - 1| ^ p := by
  obtain ⟨b, _, _, _, _, hcot, hcot₀⟩ := exists_orthonormalBasis_relativeEigenvalues g₀ g x
  set V := (g₀.volumeRatio g x) ^ (1 / p)
  have hV : 0 ≤ V := Real.rpow_nonneg (g₀.volumeRatio_nonneg g x) _
  by_cases hdim : Module.finrank ℝ E = 0
  · have h0 : g₀.cotangentNorm x α = 0 := by
      rw [hcot₀, Finset.sum_eq_zero (fun i _ ↦ (Fin.elim0 (hdim ▸ i))), Real.sqrt_zero]
    have h1 : g.cotangentNorm x α = 0 := by
      rw [hcot, Finset.sum_eq_zero (fun i _ ↦ (Fin.elim0 (hdim ▸ i))), Real.sqrt_zero]
    simp [h0, h1, Real.zero_rpow hp.ne']
  · have hne : (Finset.univ : Finset (Fin (Module.finrank ℝ E))).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hdim))
    set c : Fin (Module.finrank ℝ E) → ℝ := fun i ↦ (g₀.relativeEigenvalues g x i)⁻¹ * V
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |c i - 1|) hne
    set M := |c i₀ - 1|
    have hM : 0 ≤ M := abs_nonneg _
    let u : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := WithLp.toLp 2 fun i ↦ c i * α (b i)
    let w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := WithLp.toLp 2 fun i ↦ α (b i)
    have hu : ‖u‖ = V * g.cotangentNorm x α := by
      rw [EuclideanSpace.norm_eq, hcot, ← Real.sqrt_sq hV, ← Real.sqrt_mul (sq_nonneg V),
        Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [u, Real.norm_eq_abs, sq_abs, c]; ring
    have hw : ‖w‖ = g₀.cotangentNorm x α := by
      rw [EuclideanSpace.norm_eq, hcot₀]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp [w]
    have hdiff : ‖u - w‖ ≤ M * g₀.cotangentNorm x α := by
      rw [EuclideanSpace.norm_eq, hcot₀, ← Real.sqrt_sq hM, ← Real.sqrt_mul (sq_nonneg M),
        Finset.mul_sum]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
      simp only [u, w, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      rw [show (c i * α (b i) - α (b i)) ^ 2 = |c i - 1| ^ 2 * (α (b i)) ^ 2 by rw [sq_abs]; ring]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) (hi₀ i (Finset.mem_univ i)) 2) (sq_nonneg _)
    have hrev : |V * g.cotangentNorm x α - g₀.cotangentNorm x α| ≤ M * g₀.cotangentNorm x α :=
      calc |V * g.cotangentNorm x α - g₀.cotangentNorm x α|
          = |‖u‖ - ‖w‖| := by rw [hu, hw]
        _ ≤ ‖u - w‖ := abs_norm_sub_norm_le u w
        _ ≤ M * g₀.cotangentNorm x α := hdiff
    have hpow : |V * g.cotangentNorm x α - g₀.cotangentNorm x α| ^ p ≤
        (g₀.cotangentNorm x α) ^ p * M ^ p :=
      (Real.rpow_le_rpow (abs_nonneg _) hrev hp.le).trans_eq
        (by rw [Real.mul_rpow hM (g₀.cotangentNorm_nonneg x α), mul_comm])
    exact hpow.trans (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun i ↦ |c i - 1| ^ p)
        (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (Finset.mem_univ i₀))
      (Real.rpow_nonneg (g₀.cotangentNorm_nonneg x α) p))

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- **Continuity of each ordered relative eigenvalue** `x ↦ g₀.relativeEigenvalues g x i` on `M`
for any smoothness `k : ℕ∞ω` (including `k = 0`). -/
theorem continuous_relativeEigenvalues (i : Fin (Module.finrank ℝ E)) :
    Continuous fun x ↦ g₀.relativeEigenvalues g x i := by
  refine continuous_iff_continuousAt.mpr fun α ↦ ?_
  let S : M → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    fun y ↦ CFC.sqrt (invGramAt g₀ α y)
  let A : M → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    fun y ↦ S y * gramAt g α y * S y
  have hinv_pd (y : M) (hy : y ∈ (chartAt H α).source) : (invGramAt g₀ α y).PosDef := by
    rw [invGramAt_eq_inv]; exact (posDef_gramAt g₀ α hy).inv
  have hA_herm (y : M) : (A y).IsHermitian := by
    by_cases hy : y ∈ (chartAt H α).source
    · exact Matrix.isHermitian_sqrt_mul_mul_sqrt (invGramAt g₀ α y)
        (posDef_gramAt g α hy).isHermitian
    · have hzero : gramAt g α y = 0 := by
        ext a b
        have hy' : y ∉ (trivializationAt E (TangentSpace I) α).baseSet := by
          simpa only [TangentBundle.trivializationAt_baseSet] using hy
        rw [gramAt_apply, Riemannian.Tensor.chartLocalFrame_def,
          Trivialization.localFrame_apply_of_notMem _ _ hy', Matrix.zero_apply,
          map_zero, zero_apply]
      simp [A, hzero]
  have hS_cont : ContinuousOn S (chartAt H α).source :=
    (Matrix.contDiffOn_sqrt (𝕜 := ℝ) (k := 0)).continuousOn.comp
      (continuousOn_invGramAt g₀ α) fun y hy ↦ hinv_pd y hy
  have hA_cont : ContinuousOn (fun y ↦ (⟨A y, hA_herm y⟩ : {P // P.IsHermitian}))
      (chartAt H α).source :=
    continuousOn_iff_continuous_domRestrict.mpr <|
      (continuousOn_iff_continuous_domRestrict.mp
        ((hS_cont.mul (continuousOn_gramAt g α)).mul hS_cont)).subtype_mk fun y ↦ hA_herm y
  let idx : Fin (Fintype.card (Fin (Module.finrank ℝ E))) :=
    Fin.cast (Fintype.card_fin (Module.finrank ℝ E)).symm i.rev
  have hcont_ev : ContinuousOn (fun y ↦ Real.sqrt ((hA_herm y).eigenvalues₀ idx))
      (chartAt H α).source :=
    ((continuous_apply idx).comp Matrix.continuous_eigenvalues₀).continuousOn.comp
      hA_cont (mapsTo_univ _ _) |>.sqrt
  refine (hcont_ev.congr fun y hy ↦ ?_).continuousAt
    ((chartAt H α).open_source.mem_nhds (mem_chart_source H α))
  have hy' : y ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hy
  let b := (trivializationAt E (TangentSpace I) α).basisAt (Module.finBasis ℝ E) hy'
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g₀.toRiemannianMetric⟩
  have hchar : (g₀.relativeEndo g y).charpoly = (Matrix.toEuclideanLin (A y)).charpoly := by
    rw [← LinearMap.charpoly_toMatrix (g₀.relativeEndo g y) b,
      toMatrix_relativeEndo_chartFrame g₀ g α hy,
      ← LinearMap.charpoly_toMatrix (Matrix.toEuclideanLin (A y))
        (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ).toBasis]
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
    have hSsq : S y * S y = invGramAt g₀ α y :=
      CFC.sqrt_mul_sqrt_self _ (hinv_pd y hy).posSemidef.nonneg
    calc (invGramAt g₀ α y * gramAt g α y).charpoly
        = ((S y * S y) * gramAt g α y).charpoly := by rw [hSsq]
      _ = (S y * (S y * gramAt g α y)).charpoly := by rw [Matrix.mul_assoc]
      _ = ((S y * gramAt g α y) * S y).charpoly := Matrix.charpoly_mul_comm _ _
  have hdim_t : Module.finrank ℝ (TangentSpace I y) =
      Fintype.card (Fin (Module.finrank ℝ E)) := (Fintype.card_fin _).symm
  have heig := ((g₀.relativeEndo_isSymmetric g y).eigenvalues_eq_eigenvalues_iff
    hdim_t (Matrix.isSymmetric_toEuclideanLin_iff.mpr (hA_herm y))
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin (Module.finrank ℝ E)))).mpr hchar
  have hcast : ∀ {n m : ℕ} (hnm : n = m) (hn : Module.finrank ℝ (TangentSpace I y) = n)
      (hm : Module.finrank ℝ (TangentSpace I y) = m) (j : Fin n),
      (g₀.relativeEndo_isSymmetric g y).eigenvalues hn j =
        (g₀.relativeEndo_isSymmetric g y).eigenvalues hm (Fin.cast hnm j) := by
    rintro n _ rfl hn hm j; rfl
  rw [relativeEigenvalues_def]
  exact congrArg Real.sqrt <|
    (hcast (Fintype.card_fin (Module.finrank ℝ E)).symm rfl hdim_t i.rev).trans (congrFun heig idx)

end Spectral

/-! ### 5. Determinant–norm inequalities and cotangent Cauchy–Schwarz -/

section Inequalities
variable [FiniteDimensional ℝ E]
  (g₀ g g₁ g₂ : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))

private lemma rpow_finset_prod_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Determinant–norm AM–GM bound:** for `n = finrank ℝ E > 0`,
`det_{g₀}(g) ≤ n ^ (-n / 2) * |g|_{g₀} ^ n`. -/
theorem metricDet_le_rpow_metricNorm (hn : 0 < Module.finrank ℝ E) (x : M) :
    g₀.metricDet g x ≤
      (Module.finrank ℝ E : ℝ) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        (g₀.metricNorm g x) ^ (Module.finrank ℝ E) := by
  set n := Module.finrank ℝ E
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnorm_sq : (g₀.metricNorm g x) ^ 2 = ∑ i, (g₀.relativeEigenvalues g x i) ^ 4 := by
    rw [metricNorm_eq_sqrt_sum_rpow_four, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]
  have hw_sum : ∑ _i : Fin n, (n : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hnR.ne']
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : Fin n ↦ (n : ℝ)⁻¹) (fun i ↦ (g₀.relativeEigenvalues g x i) ^ 4)
    (fun _ _ ↦ inv_nonneg.mpr hnR.le) hw_sum (fun _ _ ↦ by positivity)
  rw [← Finset.mul_sum, ← hnorm_sq] at hamgm
  have hlhs : ∏ i : Fin n, ((g₀.relativeEigenvalues g x i) ^ 4) ^ (n : ℝ)⁻¹ =
      (g₀.metricDet g x) ^ (2 / (n : ℝ)) := by
    rw [← rpow_finset_prod_eq Finset.univ _ (fun _ _ ↦ by positivity)]
    have h4 : ∏ i : Fin n, (g₀.relativeEigenvalues g x i) ^ 4 = (g₀.metricDet g x) ^ 2 := by
      rw [metricDet_eq_prod_relativeEigenvalues_sq, ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun _ _ ↦ by ring
    rw [h4, ← Real.rpow_natCast (g₀.metricDet g x) 2, ← Real.rpow_mul (g₀.metricDet_pos g x).le,
      Nat.cast_ofNat, div_eq_mul_inv]
  rw [hlhs] at hamgm
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (g₀.metricDet_pos g x).le _) hamgm
    (show (0 : ℝ) ≤ (n : ℝ) / 2 by positivity)
  rw [← Real.rpow_mul (g₀.metricDet_pos g x).le,
    show (2 / (n : ℝ)) * ((n : ℝ) / 2) = 1 by field_simp [hnR.ne'], Real.rpow_one,
    Real.mul_rpow (inv_nonneg.mpr hnR.le) (sq_nonneg _), Real.inv_rpow hnR.le,
    ← Real.rpow_neg hnR.le, ← neg_div, ← Real.rpow_natCast (g₀.metricNorm g x) 2,
    ← Real.rpow_mul (g₀.metricNorm_nonneg g x),
    show ((2 : ℕ) : ℝ) * ((n : ℝ) / 2) = (n : ℝ) by push_cast; ring, Real.rpow_natCast] at hpow
  exact hpow

/-- **Inverse determinant–norm AM–GM bound:** `det_{g₀}(g⁻¹) ≤ n ^ (-n / 2) * |g⁻¹|_{g₀} ^ n`. -/
theorem invMetricDet_le_rpow_invMetricNorm (hn : 0 < Module.finrank ℝ E) (x : M) :
    g₀.invMetricDet g x ≤
      (Module.finrank ℝ E : ℝ) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        (g₀.invMetricNorm g x) ^ (Module.finrank ℝ E) := by
  rw [invMetricDet_eq_metricDet_symm, invMetricNorm_eq_metricNorm_symm]
  exact g.metricDet_le_rpow_metricNorm g₀ hn x

/-- **Volume-ratio–norm AM–GM bound:** `g₀.volumeRatio g x ≤ n ^ (-n / 4) * |g|_{g₀} ^ (n / 2)`. -/
theorem volumeRatio_le_rpow_metricNorm (hn : 0 < Module.finrank ℝ E) (x : M) :
    g₀.volumeRatio g x ≤
      (Module.finrank ℝ E : ℝ) ^ (-(Module.finrank ℝ E : ℝ) / 4) *
        (g₀.metricNorm g x) ^ ((Module.finrank ℝ E : ℝ) / 2) := by
  set n := Module.finrank ℝ E
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h := Real.sqrt_le_sqrt (g₀.metricDet_le_rpow_metricNorm g hn x)
  rw [metricDet_eq_volumeRatio_sq, Real.sqrt_sq (g₀.volumeRatio_nonneg g x),
    Real.sqrt_mul (Real.rpow_nonneg hnR.le _), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hnR.le, ← Real.rpow_natCast (g₀.metricNorm g x) n,
    ← Real.rpow_mul (g₀.metricNorm_nonneg g x)] at h
  convert h using 2 <;> congr 1 <;> ring

/-- **Inverse volume-ratio–norm AM–GM bound:**
`(g₀.volumeRatio g x)⁻¹ ≤ n ^ (-n / 4) * |g⁻¹|_{g₀} ^ (n / 2)`. -/
theorem inv_volumeRatio_le_rpow_invMetricNorm (hn : 0 < Module.finrank ℝ E) (x : M) :
    (g₀.volumeRatio g x)⁻¹ ≤
      (Module.finrank ℝ E : ℝ) ^ (-(Module.finrank ℝ E : ℝ) / 4) *
        (g₀.invMetricNorm g x) ^ ((Module.finrank ℝ E : ℝ) / 2) := by
  rw [← volumeRatio_symm, invMetricNorm_eq_metricNorm_symm]
  exact g.volumeRatio_le_rpow_metricNorm g₀ hn x

/-- Endomorphism of `T_x M` associated to a cotangent bilinear form `B` via `g`:
`g(L_B u, v) = B(u♭, v♭)`. -/
def cotangentBilinEndo (x : M)
    (B : (TangentSpace I x →L[ℝ] ℝ) →ₗ[ℝ] (TangentSpace I x →L[ℝ] ℝ) →ₗ[ℝ] ℝ) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  let flat : TangentSpace I x →ₗ[ℝ] (TangentSpace I x →L[ℝ] ℝ) :=
    (Riemannian.Tensor.rieszDual (I := I) x).symm.toLinearMap
  { toFun := fun u ↦
      Riemannian.Tensor.rieszDual (I := I) x
        (LinearMap.toContinuousLinearMap ((B (flat u)).comp flat))
    map_add' := fun u₁ u₂ ↦ by
      have h : LinearMap.toContinuousLinearMap ((B (flat (u₁ + u₂))).comp flat) =
          LinearMap.toContinuousLinearMap ((B (flat u₁)).comp flat) +
          LinearMap.toContinuousLinearMap ((B (flat u₂)).comp flat) := by
        ext v; simp [map_add]
      rw [h, map_add]
    map_smul' := fun c u ↦ by
      have h : LinearMap.toContinuousLinearMap ((B (flat (c • u))).comp flat) =
          c • LinearMap.toContinuousLinearMap ((B (flat u)).comp flat) := by
        ext v; simp [map_smul]
      rw [h, map_smul]; rfl }

/-- Inner-product characterization of `cotangentBilinEndo`. -/
theorem inner_cotangentBilinEndo (x : M)
    (B : (TangentSpace I x →L[ℝ] ℝ) →ₗ[ℝ] (TangentSpace I x →L[ℝ] ℝ) →ₗ[ℝ] ℝ)
    (u v : TangentSpace I x) :
    g.inner x (g.cotangentBilinEndo x B u) v =
      (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
      B ((Riemannian.Tensor.rieszDual (I := I) x).symm u)
        ((Riemannian.Tensor.rieszDual (I := I) x).symm v)) := by
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  rw [← inner_riemannianBundle, cotangentBilinEndo]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Riemannian.Tensor.inner_rieszDual,
    LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply]
  rfl

/-- Hilbert–Schmidt norm `|B|_g` of a bilinear form `B` on `T_x^* M`. -/
def cotangentBilinNorm (x : M)
    (B : (TangentSpace I x →L[ℝ] ℝ) →ₗ[ℝ] (TangentSpace I x →L[ℝ] ℝ) →ₗ[ℝ] ℝ) : ℝ :=
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  Real.sqrt (LinearMap.trace ℝ (TangentSpace I x)
    (LinearMap.adjoint (g.cotangentBilinEndo x B) ∘ₗ g.cotangentBilinEndo x B))

/-- Unfolding identity for `cotangentBilinNorm`. -/
theorem cotangentBilinNorm_def (x : M)
    (B : (TangentSpace I x →L[ℝ] ℝ) →ₗ[ℝ] (TangentSpace I x →L[ℝ] ℝ) →ₗ[ℝ] ℝ) :
    g.cotangentBilinNorm x B =
      (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
      let _ : FiniteDimensional ℝ (TangentSpace I x) :=
        VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
      Real.sqrt (LinearMap.trace ℝ (TangentSpace I x)
        (LinearMap.adjoint (g.cotangentBilinEndo x B) ∘ₗ g.cotangentBilinEndo x B))) := by
  rw [cotangentBilinNorm]

/-- Nonnegativity of `cotangentBilinNorm`. -/
theorem cotangentBilinNorm_nonneg (x : M)
    (B : (TangentSpace I x →L[ℝ] ℝ) →ₗ[ℝ] (TangentSpace I x →L[ℝ] ℝ) →ₗ[ℝ] ℝ) :
    0 ≤ g.cotangentBilinNorm x B := Real.sqrt_nonneg _

/-- Orthonormal-basis Frobenius formula for `cotangentBilinNorm`. -/
theorem cotangentBilinNorm_eq_sqrt_sum_basis (x : M)
    (B : (TangentSpace I x →L[ℝ] ℝ) →ₗ[ℝ] (TangentSpace I x →L[ℝ] ℝ) →ₗ[ℝ] ℝ)
    (e : let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
      OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x)) :
    g.cotangentBilinNorm x B =
      (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
      Real.sqrt (∑ i, ∑ j,
        (B ((Riemannian.Tensor.rieszDual (I := I) x).symm (e i))
          ((Riemannian.Tensor.rieszDual (I := I) x).symm (e j))) ^ 2)) := by
  rw [cotangentBilinNorm_def]
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  dsimp only
  congr 1
  rw [LinearMap.trace_eq_matrix_trace ℝ e.toBasis, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply,
    OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, LinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq, ← e.sum_sq_norm_inner_right (g.cotangentBilinEndo x B (e i))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, real_inner_comm, inner_riemannianBundle, inner_cotangentBilinEndo]

/-- **Cotangent bilinear Cauchy–Schwarz inequality (absolute value):**
`|B α α| ≤ |B|_g · |α|_g²`. -/
theorem cotangentBilin_apply_le (x : M)
    (B : (TangentSpace I x →L[ℝ] ℝ) →ₗ[ℝ] (TangentSpace I x →L[ℝ] ℝ) →ₗ[ℝ] ℝ)
    (α : TangentSpace I x →L[ℝ] ℝ) :
    |B α α| ≤ g.cotangentBilinNorm x B * (g.cotangentNorm x α) ^ 2 := by
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  let e : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
    (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex
      (Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_fin]; rfl))
  let a : Fin (Module.finrank ℝ E) → ℝ := fun i ↦ α (e i)
  have hα_exp : α = ∑ i, a i • (Riemannian.Tensor.rieszDual (I := I) x).symm (e i) := by
    apply (Riemannian.Tensor.rieszDual (I := I) x).injective
    rw [map_sum]
    conv_lhs => rw [← e.sum_repr (Riemannian.Tensor.rieszDual (I := I) x α)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, LinearIsometryEquiv.apply_symm_apply, OrthonormalBasis.repr_apply_apply,
      real_inner_comm, Riemannian.Tensor.inner_rieszDual]
  have hnorm_sq : (g.cotangentNorm x α) ^ 2 = ∑ i, (a i) ^ 2 := by
    rw [cotangentNorm_eq_sqrt_sum_orthonormal g x e α,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hB_exp : B α α =
      ∑ p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E),
        B ((Riemannian.Tensor.rieszDual (I := I) x).symm (e p.1))
          ((Riemannian.Tensor.rieszDual (I := I) x).symm (e p.2)) * (a p.1 * a p.2) := by
    conv_lhs => rw [hα_exp]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) ↦
      B ((Riemannian.Tensor.rieszDual (I := I) x).symm (e p.1))
        ((Riemannian.Tensor.rieszDual (I := I) x).symm (e p.2)))
    (fun p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) ↦ a p.1 * a p.2)
  rw [← hB_exp] at hcs
  have hsq_rhs :
      (∑ p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E), (a p.1 * a p.2) ^ 2) =
      ((g.cotangentNorm x α) ^ 2) ^ 2 := by
    rw [hnorm_sq, sq, Finset.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsq_lhs :
      (∑ p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E),
        (B ((Riemannian.Tensor.rieszDual (I := I) x).symm (e p.1))
          ((Riemannian.Tensor.rieszDual (I := I) x).symm (e p.2))) ^ 2) =
      (g.cotangentBilinNorm x B) ^ 2 := by
    rw [cotangentBilinNorm_eq_sqrt_sum_basis g x B e,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fintype.sum_prod_type]
  rw [hsq_lhs, hsq_rhs, ← mul_pow] at hcs
  have hsqrt := Real.sqrt_le_sqrt hcs
  rwa [Real.sqrt_sq_eq_abs,
    Real.sqrt_sq (mul_nonneg (g.cotangentBilinNorm_nonneg x B) (sq_nonneg _))] at hsqrt

/-- **Cotangent bilinear Cauchy–Schwarz inequality (signed):** `B α α ≤ |B|_g · |α|_g²`. -/
theorem cotangentBilin_self_le (x : M)
    (B : (TangentSpace I x →L[ℝ] ℝ) →ₗ[ℝ] (TangentSpace I x →L[ℝ] ℝ) →ₗ[ℝ] ℝ)
    (α : TangentSpace I x →L[ℝ] ℝ) :
    B α α ≤ g.cotangentBilinNorm x B * (g.cotangentNorm x α) ^ 2 :=
  (le_abs_self _).trans (g.cotangentBilin_apply_le x B α)

private lemma cotangentBilinEndo_cotangentInnerBilin
    (h : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x)) (x : M) :
    g.cotangentBilinEndo x (h.cotangentInnerBilin x) = h.relativeEndo g x := by
  ext u
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_riemannianBundle, inner_riemannianBundle, inner_cotangentBilinEndo,
    cotangentInnerBilin_apply, cotangentInner_eq_apply_rieszDual]
  have hflat (a w : TangentSpace I x) :
      ((Riemannian.Tensor.rieszDual (I := I) x).symm a) w = g.inner x a w := by
    rw [← inner_riemannianBundle, ← Riemannian.Tensor.inner_rieszDual,
      LinearIsometryEquiv.apply_symm_apply]
  let φv : TangentSpace I x →L[ℝ] ℝ := (Riemannian.Tensor.rieszDual (I := I) x).symm v
  let φu : TangentSpace I x →L[ℝ] ℝ := (Riemannian.Tensor.rieszDual (I := I) x).symm u
  have hv_dual : (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨h.toRiemannianMetric⟩
      Riemannian.Tensor.rieszDual (I := I) x φv) = h.relativeEndo g x v := by
    refine (h.eq_relativeEndo_iff g x).mpr fun w ↦ ?_
    let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨h.toRiemannianMetric⟩
    rw [← inner_riemannianBundle, Riemannian.Tensor.inner_rieszDual]
    exact hflat v w
  change φu (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨h.toRiemannianMetric⟩
    Riemannian.Tensor.rieszDual (I := I) x φv) = g.inner x (h.relativeEndo g x u) v
  rw [hv_dual]
  dsimp only [φu]
  rw [hflat]
  have hsym := g.relativeEndo_symm_isSymmetric h x u v
  simpa only [inner_riemannianBundle] using hsym.symm

/-- Bridge from `cotangentBilinNorm` to `invMetricNorm`. -/
theorem cotangentBilinNorm_invMetric_eq
    (h : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x)) (x : M) :
    g.cotangentBilinNorm x (h.cotangentInnerBilin x) = g.invMetricNorm h x := by
  rw [cotangentBilinNorm_def, invMetricNorm_def, cotangentBilinEndo_cotangentInnerBilin]
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  dsimp only
  rw [(g.relativeEndo_symm_isSymmetric h x).adjoint_eq]

/-- Bridge from `cotangentBilinNorm` of a difference of dual metrics to `invMetricDiffNorm`. -/
theorem cotangentBilinNorm_sub_invMetric_eq (x : M) :
    g.cotangentBilinNorm x (g₁.cotangentInnerBilin x - g₂.cotangentInnerBilin x) =
      g.invMetricDiffNorm g₁ g₂ x := by
  rw [cotangentBilinNorm_def, invMetricDiffNorm_def]
  have hendo : g.cotangentBilinEndo x (g₁.cotangentInnerBilin x - g₂.cotangentInnerBilin x) =
      g₁.relativeEndo g x - g₂.relativeEndo g x := by
    ext u
    let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
    refine ext_inner_right ℝ fun v ↦ ?_
    have h1 := g.inner_cotangentBilinEndo x (g₁.cotangentInnerBilin x) u v
    have h2 := g.inner_cotangentBilinEndo x (g₂.cotangentInnerBilin x) u v
    rw [cotangentBilinEndo_cotangentInnerBilin] at h1 h2
    rw [inner_riemannianBundle, inner_riemannianBundle, inner_cotangentBilinEndo,
      LinearMap.sub_apply, map_sub, sub_apply]
    dsimp only at h1 h2 ⊢
    rw [LinearMap.sub_apply, LinearMap.sub_apply, h1, h2]
  rw [hendo]
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  dsimp only
  rw [((g.relativeEndo_symm_isSymmetric g₁ x).sub
    (g.relativeEndo_symm_isSymmetric g₂ x)).adjoint_eq]

/-- Direct quadratic comparison: `|α|_{g₀}² ≤ |g|_{g₀} · |α|_g²`. -/
theorem cotangentNorm_sq_le_metricNorm_mul (x : M) (α : TangentSpace I x →L[ℝ] ℝ) :
    (g₀.cotangentNorm x α) ^ 2 ≤ g₀.metricNorm g x * (g.cotangentNorm x α) ^ 2 := by
  have h := g.cotangentBilin_self_le x (g₀.cotangentInnerBilin x) α
  rwa [cotangentInnerBilin_apply, cotangentInner_self_eq_sq,
    cotangentBilinNorm_invMetric_eq, invMetricNorm_eq_metricNorm_symm] at h

/-- Quadratic cotangent perturbation bound weighted by `|α|_g²`:
`||α|_g² - |α|_{g₀}²| ≤ |g - g₀|_{g₀} · |α|_g²`. -/
theorem abs_cotangentNorm_sq_sub_le (x : M) (α : TangentSpace I x →L[ℝ] ℝ) :
    |(g.cotangentNorm x α) ^ 2 - (g₀.cotangentNorm x α) ^ 2| ≤
      g₀.metricDiffNorm g g₀ x * (g.cotangentNorm x α) ^ 2 := by
  have h := g.cotangentBilin_apply_le x (g.cotangentInnerBilin x - g₀.cotangentInnerBilin x) α
  simpa only [LinearMap.sub_apply, cotangentInnerBilin_apply, cotangentInner_self_eq_sq,
    cotangentBilinNorm_sub_invMetric_eq, invMetricDiffNorm_symm] using h

/-- Quadratic cotangent perturbation bound weighted by `|α|_{g₀}²`:
`||α|_g² - |α|_{g₀}²| ≤ |g⁻¹ - g₀⁻¹|_{g₀} · |α|_{g₀}²`. -/
theorem abs_cotangentNorm_sq_sub_le_right (x : M) (α : TangentSpace I x →L[ℝ] ℝ) :
    |(g.cotangentNorm x α) ^ 2 - (g₀.cotangentNorm x α) ^ 2| ≤
      g₀.invMetricDiffNorm g g₀ x * (g₀.cotangentNorm x α) ^ 2 := by
  have h := g₀.cotangentBilin_apply_le x (g.cotangentInnerBilin x - g₀.cotangentInnerBilin x) α
  simpa only [LinearMap.sub_apply, cotangentInnerBilin_apply, cotangentInner_self_eq_sq,
    cotangentBilinNorm_sub_invMetric_eq] using h

end Inequalities

/-! ### 6. Scaling of geodesic distance and volume under constant metric rescaling -/

section RescaleDistanceVolume

/-- Constant rescaling of `edist`: rescaling `g` by `c²` (`c > 0`) scales `edist` by `c`. -/
theorem edist_rescale_const_sq
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (x y : M) :
    (g.rescale (fun _ ↦ c ^ 2) contMDiff_const fun _ ↦ sq_pos_of_pos hc).edist x y =
      ENNReal.ofReal c * g.edist x y :=
  le_antisymm
    (edist_le_mul_of_forall_inner_le hc (fun _ _ ↦ by simp [rescale_inner]) x y)
    (mul_edist_le_of_forall_inner_le hc.le (fun _ _ ↦ by simp [rescale_inner]) x y)

/-- Constant rescaling of `volume`: rescaling `g` by `c²` (`c > 0`) scales `volume` by `c ^ n`. -/
theorem volume_rescale_const_sq [FiniteDimensional ℝ E] [MeasurableSpace M] [BorelSpace M]
    [LindelofSpace M] (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) :
    (g.rescale (fun _ ↦ c ^ 2) contMDiff_const fun _ ↦ sq_pos_of_pos hc).volume =
      ENNReal.ofReal (c ^ Module.finrank ℝ E) • g.volume := by
  rw [g.volume_eq_withDensity_volumeRatio
    (g.rescale (fun _ ↦ c ^ 2) contMDiff_const fun _ ↦ sq_pos_of_pos hc)]
  have hratio : (fun x ↦ ENNReal.ofReal (g.volumeRatio
      (g.rescale (fun _ ↦ c ^ 2) contMDiff_const fun _ ↦ sq_pos_of_pos hc) x)) =
      fun _ ↦ ENNReal.ofReal (c ^ Module.finrank ℝ E) := by
    funext x; rw [volumeRatio_rescale_const, Real.sqrt_sq hc.le]
  rw [hratio, withDensity_const]

end RescaleDistanceVolume

/-! ### 7. Concrete non-degenerate witness on `UnitAddTorus (Fin 3)` -/

section Witness
/-- Concrete non-degenerate witness on the flat `3`-torus `UnitAddTorus (Fin 3)`: comparing
`g₀ = UnitAddTorus.flatMetric 3` against `g = 4 • g₀` yields `metricNorm = 4 * √3`,
`invMetricNorm = (1 / 4) * √3`, `metricDet = 64`, `volumeRatio = 8`, and
`relativeEigenvalues = ![2, 2, 2]`. -/
theorem flatTorusThree_rescale_four_witness (x : UnitAddTorus (Fin 3)) :
    let g₀ := UnitAddTorus.flatMetric 3
    let g := g₀.rescale (fun _ ↦ (4 : ℝ)) contMDiff_const (fun _ ↦ by norm_num)
    g₀.metricNorm g x = 4 * Real.sqrt 3 ∧
      g₀.invMetricNorm g x = (1 / 4 : ℝ) * Real.sqrt 3 ∧
      g₀.metricDet g x = 64 ∧
      g₀.volumeRatio g x = 8 ∧
      (∀ i, g₀.relativeEigenvalues g x i = 2) ∧
      (fun i : Fin 3 ↦ g₀.relativeEigenvalues g x
        (i.cast (Module.finrank_fin_fun ℝ).symm)) = ![2, 2, 2] := by
  intro g₀ g
  have hrank : Module.finrank ℝ (Fin 3 → ℝ) = 3 := Module.finrank_fin_fun ℝ
  have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  refine ⟨by rw [metricNorm_rescale_const, hrank]; norm_num, by
    rw [invMetricNorm_rescale_const, hrank]; norm_num, by
    rw [metricDet_rescale_const, hrank]; norm_num, by
    rw [volumeRatio_rescale_const, hrank, hsqrt4]; norm_num, fun _ ↦ by
    rw [relativeEigenvalues_rescale_const, hsqrt4], funext fun i ↦ by
    fin_cases i <;> simp [g, relativeEigenvalues_rescale_const, hsqrt4]⟩
end Witness

end Bundle.ContMDiffRiemannianMetric
