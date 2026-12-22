module

public import PaperLib.Geometry.Contact.Paracontact
public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.MetricLieGroup.SolvableSemidirect
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Lorentzian Almost Paracontact Manifolds, `(LCS)_n`-Manifolds, and LP-Cosymplectic Manifolds

Pointwise and smooth differential-geometric foundations of Lorentzian almost paracontact
geometry in the Matsumoto normalization (`η ξ = -1`, `φ² v = v + η v • ξ`,
`g(φ u, φ v) = g(u, v) + η(u) η(v)` with Lorentzian signature `(dim M - 1, 1)`), together with
the structure theory of `(LCS)_n`-manifolds and LP-cosymplectic manifolds, and curved
`3`-dimensional and flat `5`-dimensional separating witnesses.

## Main declarations

- **Pointwise algebra (`ContactGeometry.LorentzianAlmostParacontactStructure`)**:
  `φ_ξ`, `η_φ`, `φ_φ_φ`, `ker_φ`, `range_φ`, `isCompl_ker_η_span_ξ`, `horizProj`,
  `toParacontactStructure`, `ofParacontactStructure`, `toParacontactStructureEquiv`,
  `IsCompatibleMetric` (`apply_ξ_right`, `apply_ξ_left`, `apply_ξ_ξ`, `apply_φ_left`,
  `nondegenerate_restrict_ker`), `isCompatibleMetric_and_signature_of_posDef_ker`, and
  `IsCompatibleMetric.posDef_ker_of_sigNeg_eq_one`.
- **Smooth manifold structures (`ContactGeometry.LorentzianAlmostParacontactMetricStructure`)**:
  `φ`, `ξ`, `η`, `φCLM`, `ηCLM`, `cov`, `covDerivPhi`, `covDerivEta`, `twoDEta`,
  `timeOrientation`, `isCompatibleMetric`, metric duality (`metric_ξ_right`, `metric_ξ_ξ`,
  `metric_φ_left`), smoothness (`contMDiff_φ_apply`, `contMDiff_η_apply`), and connection laws
  (`covDerivPhi_ξ`, `covDerivEta_eq_metric_cov_ξ`, `metric_cov_ξ_ξ_eq_zero`,
  `twoDEta_eq_covDerivEta`).
- **`(LCS)_n`-manifolds and LP-cosymplectic manifolds (`ContactGeometry`)**:
  `LorentzianAlmostParacontactMetricStructure.IsLCSManifold`, `IsLCSManifold.φ_eq_add_η_smul_ξ`,
  `IsLCSManifold.covDerivPhi_eq`, `IsLCSManifold.twoDEta_eq_zero`,
  `IsLCSManifold.curvatureTensor_ξ_right`, `isLCSManifold_of_φ_eq_of_cov_ξ_eq`,
  `IsLPCosymplectic`, `isLPCosymplectic_iff_covDerivPhi_eq_zero`, and
  `IsLPCosymplectic.not_isLCSManifold`.
- **Witnesses (`ContactGeometry`)**:
  - Curved `3`-dimensional warped-product `(LCS)_3`-manifold (`-dt² + e^{2t}(dx² + dy²)`):
    `warped3Metric`, `isLorentzianMetric_warped3Metric`, `warped3LCS`, `isLCSManifold_warped3LCS`,
    `not_isLPCosymplectic_warped3LCS`, `warped3LCS_curvature_ne_zero`.
  - Flat `5`-dimensional LP-cosymplectic manifold (`-dt² + dx₁² + dx₂² + dx₃² + dx₄²`):
    `minkowski5Metric`, `isLorentzianMetric_minkowski5Metric`, `minkowski5LPCosymplectic`,
    `isLPCosymplectic_minkowski5`, `not_isLCSManifold_minkowski5`.

## References

* Payel Karmakar, *CR-submanifolds of Some Lorentzian Manifolds and K-manifolds*,
  arXiv:2106.04946 (2021) (source licensed under CC BY 4.0).
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold VectorField
open scoped ContDiff Manifold

noncomputable section

namespace ContactGeometry

open TauCeti (ParacontactStructure)

/-! ### 1. Pointwise Lorentzian Almost Paracontact Structures -/

/-- A pointwise **Lorentzian almost paracontact structure** `(φ, ξ, η)` on a real module `V`
in the Matsumoto normalization consists of a real-linear endomorphism `φ : V →ₗ[ℝ] V`, a
characteristic (Reeb) vector `ξ : V`, and a `1`-form `η : Module.Dual ℝ V` satisfying
`η ξ = -1` and `φ (φ v) = v + η v • ξ` for all `v : V`. -/
structure LorentzianAlmostParacontactStructure (V : Type*) [AddCommGroup V] [Module ℝ V] where
  /-- The real-linear `(1, 1)`-tensor `φ`. -/
  φ : V →ₗ[ℝ] V
  /-- The characteristic (Reeb) vector `ξ`. -/
  ξ : V
  /-- The characteristic `1`-form `η`. -/
  η : Module.Dual ℝ V
  /-- Normalization `η(ξ) = -1`. -/
  η_ξ : η ξ = -1
  /-- Defining identity `φ(φ(v)) = v + η(v) ξ`. -/
  φ_apply_φ : ∀ v : V, φ (φ v) = v + η v • ξ

namespace LorentzianAlmostParacontactStructure

section Module

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Coercion of a Lorentzian almost paracontact structure to a function via `φ`. -/
instance instCoeFun : CoeFun (LorentzianAlmostParacontactStructure V) (fun _ ↦ V → V) :=
  ⟨fun S ↦ S.φ⟩

/-- Two Lorentzian almost paracontact structures with the same `(φ, ξ, η)` are equal. -/
@[ext]
theorem ext {S₁ S₂ : LorentzianAlmostParacontactStructure V}
    (hφ : ∀ v, S₁.φ v = S₂.φ v) (hξ : S₁.ξ = S₂.ξ) (hη : ∀ v, S₁.η v = S₂.η v) :
    S₁ = S₂ := by
  cases S₁; cases S₂; simp only [mk.injEq]
  exact ⟨LinearMap.ext hφ, hξ, LinearMap.ext hη⟩

attribute [simp, grind =] LorentzianAlmostParacontactStructure.η_ξ
  LorentzianAlmostParacontactStructure.φ_apply_φ

/-- The characteristic vector `ξ` is nonzero. -/
theorem ξ_ne_zero (S : LorentzianAlmostParacontactStructure V) : S.ξ ≠ 0 := by
  intro h; have h1 := S.η_ξ; rw [h, map_zero] at h1; norm_num at h1

/-- The `1`-form `η` is nonzero. -/
theorem η_ne_zero (S : LorentzianAlmostParacontactStructure V) : S.η ≠ 0 := by
  intro h; have h1 := S.η_ξ; rw [h, LinearMap.zero_apply] at h1; norm_num at h1

/-- The endomorphism `φ` vanishes on the characteristic vector `ξ`. -/
@[simp, grind =]
theorem φ_ξ (S : LorentzianAlmostParacontactStructure V) : S.φ S.ξ = 0 := by
  set u := S.φ S.ξ
  have hu1 : S.φ u = 0 := by
    change S.φ (S.φ S.ξ) = 0; rw [S.φ_apply_φ, S.η_ξ]; simp
  have hu2 : u = -S.η u • S.ξ := by
    have h := S.φ_apply_φ u; rw [hu1, map_zero, eq_comm, add_eq_zero_iff_eq_neg] at h
    simpa [neg_smul] using h
  have hu3 : S.η u * S.η u = 0 := by
    have h := congrArg S.φ hu2
    rw [hu1, map_smul, show S.φ S.ξ = u from rfl, hu2, smul_smul] at h
    simpa [map_smul, S.η_ξ] using (congrArg S.η h).symm
  rw [hu2, mul_self_eq_zero.mp hu3, neg_zero, zero_smul]

/-- Applying `φ` three times recovers `φ`: `φ (φ (φ v)) = φ v`. -/
@[grind =]
theorem φ_φ_φ (S : LorentzianAlmostParacontactStructure V) (v : V) :
    S.φ (S.φ (S.φ v)) = S.φ v := by
  rw [S.φ_apply_φ v, map_add, map_smul, S.φ_ξ, smul_zero, add_zero]

/-- The `1`-form `η` vanishes on the image of `φ`: `η (φ v) = 0`. -/
@[simp, grind =]
theorem η_φ (S : LorentzianAlmostParacontactStructure V) (v : V) : S.η (S.φ v) = 0 := by
  have h1 := S.φ_φ_φ v
  rw [S.φ_apply_φ (S.φ v)] at h1
  have h2 : S.η (S.φ v) • S.ξ = 0 := by
    simpa only [add_sub_cancel_left, sub_self] using congrArg (fun x ↦ x - S.φ v) h1
  simpa [map_smul, S.η_ξ] using congrArg S.η h2

/-- Negating `φ` preserves the Lorentzian almost paracontact axioms with the same `(ξ, η)`. -/
@[expose] def negPhi (S : LorentzianAlmostParacontactStructure V) :
    LorentzianAlmostParacontactStructure V :=
  ⟨-S.φ, S.ξ, S.η, S.η_ξ, fun v ↦ by simp⟩

theorem negPhi_def (S : LorentzianAlmostParacontactStructure V) :
    S.negPhi = ⟨-S.φ, S.ξ, S.η, S.η_ξ, fun v ↦ by simp⟩ := rfl

@[simp, grind =] theorem negPhi_φ (S : LorentzianAlmostParacontactStructure V) :
    S.negPhi.φ = -S.φ := rfl

@[simp, grind =] theorem negPhi_ξ (S : LorentzianAlmostParacontactStructure V) :
    S.negPhi.ξ = S.ξ := rfl

@[simp, grind =] theorem negPhi_η (S : LorentzianAlmostParacontactStructure V) :
    S.negPhi.η = S.η := rfl

/-- Horizontal projection `u ↦ u + η(u) ξ = φ² u` onto the hyperplane `ker η`. -/
@[expose] def horizProj (S : LorentzianAlmostParacontactStructure V) : V →ₗ[ℝ] V :=
  LinearMap.id + S.η.smulRight S.ξ

theorem horizProj_def (S : LorentzianAlmostParacontactStructure V) :
    S.horizProj = LinearMap.id + S.η.smulRight S.ξ := rfl

@[simp, grind =] theorem horizProj_apply (S : LorentzianAlmostParacontactStructure V) (u : V) :
    S.horizProj u = u + S.η u • S.ξ := rfl

theorem horizProj_eq_φ_φ (S : LorentzianAlmostParacontactStructure V) (u : V) :
    S.horizProj u = S.φ (S.φ u) := (S.φ_apply_φ u).symm

@[grind =] theorem horizProj_ξ (S : LorentzianAlmostParacontactStructure V) :
    S.horizProj S.ξ = 0 := by simp

@[grind =] theorem η_horizProj (S : LorentzianAlmostParacontactStructure V) (u : V) :
    S.η (S.horizProj u) = 0 := by simp

theorem horizProj_mem_ker_η (S : LorentzianAlmostParacontactStructure V) (u : V) :
    S.horizProj u ∈ LinearMap.ker S.η := LinearMap.mem_ker.mpr (S.η_horizProj u)

@[grind =] theorem φ_horizProj (S : LorentzianAlmostParacontactStructure V) (u : V) :
    S.φ (S.horizProj u) = S.φ u := by simp

theorem horizProj_sub_smul_ξ (S : LorentzianAlmostParacontactStructure V) (u : V) :
    S.horizProj u - S.η u • S.ξ = u := by simp

/-- The kernel of `φ` is the line `ℝ ∙ ξ` spanned by the characteristic vector. -/
theorem ker_φ (S : LorentzianAlmostParacontactStructure V) : LinearMap.ker S.φ = ℝ ∙ S.ξ := by
  ext v; rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  refine ⟨fun hv ↦ ⟨-S.η v, ?_⟩, fun ⟨c, hc⟩ ↦ by rw [← hc, map_smul, S.φ_ξ, smul_zero]⟩
  have h := S.φ_apply_φ v; rw [hv, map_zero, eq_comm, add_eq_zero_iff_eq_neg] at h
  simpa [neg_smul] using h.symm

/-- The image of `φ` is the hyperplane `ker η`. -/
theorem range_φ (S : LorentzianAlmostParacontactStructure V) :
    LinearMap.range S.φ = LinearMap.ker S.η := by
  ext w; rw [LinearMap.mem_range, LinearMap.mem_ker]
  exact ⟨fun ⟨v, hv⟩ ↦ hv ▸ S.η_φ v, fun hw ↦ ⟨S.φ w, by rw [S.φ_apply_φ, hw, zero_smul, add_zero]⟩⟩

/-- The vector space `V` splits as the direct sum `ker η ⊕ ℝ ∙ ξ`. -/
theorem isCompl_ker_η_span_ξ (S : LorentzianAlmostParacontactStructure V) :
    IsCompl (LinearMap.ker S.η) (ℝ ∙ S.ξ) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  refine ⟨eq_bot_iff.mpr fun v hv ↦ ?_, eq_top_iff.mpr fun v _ ↦ Submodule.mem_sup.mpr ?_⟩
  · rcases Submodule.mem_inf.mp hv with ⟨hv_ker, hv_span⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv_span
    rw [LinearMap.mem_ker, map_smul, S.η_ξ, smul_eq_mul] at hv_ker
    have hc : c = 0 := by linarith
    rw [hc, zero_smul]; exact Submodule.zero_mem _
  · refine ⟨S.horizProj v, S.horizProj_mem_ker_η v, -(S.η v) • S.ξ,
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self S.ξ), by simp⟩

/-- Convert a Lorentzian almost paracontact structure `(φ, ξ, η)` (`η ξ = -1`) to a
`TauCeti.ParacontactStructure` `(φ, ξ, -η)` (`(-η) ξ = 1`). -/
@[expose] def toParacontactStructure (S : LorentzianAlmostParacontactStructure V) :
    ParacontactStructure V :=
  ⟨S.φ, S.ξ, -S.η, by simp, fun v ↦ by simp [sub_neg_eq_add]⟩

theorem toParacontactStructure_def (S : LorentzianAlmostParacontactStructure V) :
    S.toParacontactStructure = ⟨S.φ, S.ξ, -S.η, by simp, fun v ↦ by simp [sub_neg_eq_add]⟩ :=
  rfl

@[simp, grind =] theorem toParacontactStructure_φ (S : LorentzianAlmostParacontactStructure V) :
    S.toParacontactStructure.φ = S.φ := rfl

@[simp, grind =] theorem toParacontactStructure_ξ (S : LorentzianAlmostParacontactStructure V) :
    S.toParacontactStructure.ξ = S.ξ := rfl

@[simp, grind =] theorem toParacontactStructure_η (S : LorentzianAlmostParacontactStructure V) :
    S.toParacontactStructure.η = -S.η := rfl

/-- Convert a `TauCeti.ParacontactStructure` `(φ, ξ, η)` (`η ξ = 1`) to a Lorentzian almost
paracontact structure `(φ, ξ, -η)` (`(-η) ξ = -1`). -/
@[expose] def ofParacontactStructure (S : ParacontactStructure V) :
    LorentzianAlmostParacontactStructure V :=
  ⟨S.φ, S.ξ, -S.η, by simp, fun v ↦ by simp [sub_eq_add_neg]⟩

theorem ofParacontactStructure_def (S : ParacontactStructure V) :
    ofParacontactStructure S = ⟨S.φ, S.ξ, -S.η, by simp, fun v ↦ by simp [sub_eq_add_neg]⟩ := rfl

@[simp, grind =] theorem ofParacontactStructure_φ (S : ParacontactStructure V) :
    (ofParacontactStructure S).φ = S.φ := rfl

@[simp, grind =] theorem ofParacontactStructure_ξ (S : ParacontactStructure V) :
    (ofParacontactStructure S).ξ = S.ξ := rfl

@[simp, grind =] theorem ofParacontactStructure_η (S : ParacontactStructure V) :
    (ofParacontactStructure S).η = -S.η := rfl

@[simp] theorem toParacontactStructure_ofParacontactStructure (S : ParacontactStructure V) :
    (ofParacontactStructure S).toParacontactStructure = S := by ext <;> simp

@[simp] theorem ofParacontactStructure_toParacontactStructure
    (S : LorentzianAlmostParacontactStructure V) :
    ofParacontactStructure S.toParacontactStructure = S := by ext <;> simp

/-- Equivalence between `LorentzianAlmostParacontactStructure V` and `ParacontactStructure V`
given by negating `η`. -/
@[expose] def toParacontactStructureEquiv :
    LorentzianAlmostParacontactStructure V ≃ ParacontactStructure V where
  toFun := toParacontactStructure; invFun := ofParacontactStructure
  left_inv := ofParacontactStructure_toParacontactStructure
  right_inv := toParacontactStructure_ofParacontactStructure

/-! #### Pointwise Compatible Metrics -/

/-- A real bilinear form `g` on `V` is **compatible** with a Lorentzian almost paracontact
structure `S = (φ, ξ, η)` if `g` is symmetric, nondegenerate, and satisfies
`g(φ u, φ v) = g(u, v) + η(u) η(v)`. -/
@[expose] def IsCompatibleMetric (S : LorentzianAlmostParacontactStructure V)
    (g : LinearMap.BilinForm ℝ V) : Prop :=
  g.IsSymm ∧ g.Nondegenerate ∧ ∀ u v : V, g (S.φ u) (S.φ v) = g u v + S.η u * S.η v

theorem isCompatibleMetric_def (S : LorentzianAlmostParacontactStructure V)
    (g : LinearMap.BilinForm ℝ V) :
    S.IsCompatibleMetric g ↔
      g.IsSymm ∧ g.Nondegenerate ∧ ∀ u v : V, g (S.φ u) (S.φ v) = g u v + S.η u * S.η v :=
  Iff.rfl

@[grind =] theorem isCompatibleMetric_iff (S : LorentzianAlmostParacontactStructure V)
    (g : LinearMap.BilinForm ℝ V) :
    S.IsCompatibleMetric g ↔
      g.IsSymm ∧ g.Nondegenerate ∧ ∀ u v : V, g (S.φ u) (S.φ v) = g u v + S.η u * S.η v :=
  Iff.rfl

namespace IsCompatibleMetric

variable {S : LorentzianAlmostParacontactStructure V} {g : LinearMap.BilinForm ℝ V}

theorem isSymm (hg : S.IsCompatibleMetric g) : g.IsSymm := hg.1

theorem nondegenerate (hg : S.IsCompatibleMetric g) : g.Nondegenerate := hg.2.1

theorem apply_φ_φ (hg : S.IsCompatibleMetric g) (u v : V) :
    g (S.φ u) (S.φ v) = g u v + S.η u * S.η v := hg.2.2 u v

theorem apply_comm (hg : S.IsCompatibleMetric g) (u v : V) : g u v = g v u := hg.isSymm.eq u v

/-- Metric duality `g(u, ξ) = η(u)`. -/
@[simp, grind =] theorem apply_ξ_right (hg : S.IsCompatibleMetric g) (u : V) :
    g u S.ξ = S.η u := by
  have h := hg.apply_φ_φ u S.ξ; rw [S.φ_ξ, map_zero, S.η_ξ] at h; linarith

/-- Metric duality `g(ξ, u) = η(u)`. -/
@[simp, grind =] theorem apply_ξ_left (hg : S.IsCompatibleMetric g) (u : V) :
    g S.ξ u = S.η u := by rw [hg.apply_comm, hg.apply_ξ_right]

/-- The characteristic vector `ξ` has Lorentzian unit timelike norm `g(ξ, ξ) = -1`. -/
@[grind =] theorem apply_ξ_ξ (hg : S.IsCompatibleMetric g) : g S.ξ S.ξ = -1 := by
  rw [hg.apply_ξ_right, S.η_ξ]

@[grind =] theorem apply_φ_ξ (hg : S.IsCompatibleMetric g) (u : V) :
    g (S.φ u) S.ξ = 0 := by rw [hg.apply_ξ_right, S.η_φ]

@[grind =] theorem apply_ξ_φ (hg : S.IsCompatibleMetric g) (u : V) :
    g S.ξ (S.φ u) = 0 := by rw [hg.apply_ξ_left, S.η_φ]

/-- **Self-adjointness of `φ`**: `g(φ u, v) = g(u, φ v)`. -/
theorem apply_φ_left (hg : S.IsCompatibleMetric g) (u v : V) : g (S.φ u) v = g u (S.φ v) := by
  have h := hg.apply_φ_φ u (S.φ v)
  rw [S.φ_apply_φ, S.η_φ, mul_zero, add_zero, map_add, map_smul, smul_eq_mul, hg.apply_φ_ξ,
    mul_zero, add_zero] at h
  exact h

theorem apply_φ_right (hg : S.IsCompatibleMetric g) (u v : V) :
    g u (S.φ v) = g (S.φ u) v := (hg.apply_φ_left u v).symm

theorem apply_φ_comm (hg : S.IsCompatibleMetric g) (u v : V) :
    g (S.φ u) v = g (S.φ v) u := by rw [hg.apply_φ_left, hg.apply_comm]

/-- Restriction of a compatible metric `g` to the hyperplane `ker η` is nondegenerate. -/
theorem nondegenerate_restrict_ker (hg : S.IsCompatibleMetric g) :
    (g.restrict (LinearMap.ker S.η)).Nondegenerate := by
  refine ⟨fun ⟨u, hu⟩ h ↦ Subtype.ext ?_, fun ⟨v, hv⟩ h ↦ Subtype.ext ?_⟩
  · refine hg.nondegenerate.1 u fun w ↦ ?_
    have hpw : g u (S.horizProj w) = 0 := h ⟨S.horizProj w, S.horizProj_mem_ker_η w⟩
    rw [← S.horizProj_sub_smul_ξ w, map_sub, map_smul, smul_eq_mul, hpw, hg.apply_ξ_right,
      LinearMap.mem_ker.mp hu, mul_zero, sub_zero]
  · refine hg.nondegenerate.2 v fun w ↦ ?_
    have hpw : g (S.horizProj w) v = 0 := h ⟨S.horizProj w, S.horizProj_mem_ker_η w⟩
    rw [← S.horizProj_sub_smul_ξ w, map_sub, LinearMap.sub_apply, map_smul,
      LinearMap.smul_apply, smul_eq_mul, hpw, hg.apply_ξ_left,
      LinearMap.mem_ker.mp hv, mul_zero, sub_zero]

end IsCompatibleMetric

end Module

section FiniteDim

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- Every finite-dimensional real vector space admitting a Lorentzian almost paracontact
structure has dimension at least `1`. -/
theorem one_le_finrank (S : LorentzianAlmostParacontactStructure V) :
    1 ≤ Module.finrank ℝ V := by
  have : Nontrivial V := ⟨⟨S.ξ, 0, S.ξ_ne_zero⟩⟩
  exact Module.finrank_pos

/-- The hyperplane `ker η` has dimension `dim V - 1`. -/
theorem finrank_ker_η (S : LorentzianAlmostParacontactStructure V) :
    Module.finrank ℝ (LinearMap.ker S.η) = Module.finrank ℝ V - 1 := by
  have hdim := Submodule.finrank_add_eq_of_isCompl S.isCompl_ker_η_span_ξ
  have hξ : Module.finrank ℝ (ℝ ∙ S.ξ) = 1 := finrank_span_singleton S.ξ_ne_zero
  omega

/-- A symmetric bilinear form `g` satisfying `g(φ u, φ v) = g(u, v) + η(u) η(v)` whose
restriction to `ker η` is positive definite is automatically nondegenerate (hence compatible) and
has Lorentzian signature `(dim V - 1, 1)`. -/
theorem isCompatibleMetric_and_signature_of_posDef_ker
    (S : LorentzianAlmostParacontactStructure V) {g : LinearMap.BilinForm ℝ V}
    (hsymm : g.IsSymm)
    (hφ : ∀ u v : V, g (S.φ u) (S.φ v) = g u v + S.η u * S.η v)
    (hpos : (g.restrict (LinearMap.ker S.η)).toQuadraticMap.PosDef) :
    S.IsCompatibleMetric g ∧
      sigPos g.toQuadraticMap = Module.finrank ℝ V - 1 ∧
      sigNeg g.toQuadraticMap = 1 := by
  have hξ_right (u : V) : g u S.ξ = S.η u := by
    have h := hφ u S.ξ; rw [S.φ_ξ, map_zero, S.η_ξ] at h; linarith
  have hξ_ξ : g S.ξ S.ξ = -1 := by rw [hξ_right, S.η_ξ]
  have hnd : g.Nondegenerate := by
    have hL : g.SeparatingLeft := fun u hu ↦ by
      have hηu : S.η u = 0 := by rw [← hξ_right]; exact hu S.ξ
      have huu : (g.restrict (LinearMap.ker S.η)).toQuadraticMap
          ⟨u, LinearMap.mem_ker.mpr hηu⟩ = 0 := hu u
      have hu0 : (⟨u, LinearMap.mem_ker.mpr hηu⟩ : LinearMap.ker S.η) = 0 := by
        by_contra hne; exact (hpos _ hne).ne' huu
      exact congrArg Subtype.val hu0
    exact ⟨hL, fun v hv ↦ hL v fun u ↦ (hsymm.eq v u).symm ▸ hv u⟩
  have hB_le : ∀ w ∈ (ℝ ∙ S.ξ), g.toQuadraticMap w ≤ 0 := by
    intro w hw; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    change g (c • S.ξ) (c • S.ξ) ≤ 0
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hξ_ξ]; nlinarith [sq_nonneg c]
  have hB_negDef : ((-g.toQuadraticMap).restrict (ℝ ∙ S.ξ)).PosDef := by
    rintro ⟨w, hw⟩ hw0; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    have hc : c ≠ 0 := by rintro rfl; exact hw0 (by simp)
    change 0 < -g (c • S.ξ) (c • S.ξ)
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hξ_ξ]
    nlinarith [mul_self_pos.mpr hc]
  exact ⟨⟨hsymm, hnd, hφ⟩,
    by rw [QuadraticForm.sigPos_eq_finrank_of_isCompl_of_posDef g.toQuadraticMap
      S.isCompl_ker_η_span_ξ hpos hB_le, S.finrank_ker_η],
    by rw [QuadraticForm.sigNeg_eq_finrank_of_isCompl_of_negDef g.toQuadraticMap
      S.isCompl_ker_η_span_ξ.symm hB_negDef (fun u hu ↦ hpos.nonneg ⟨u, hu⟩),
      finrank_span_singleton S.ξ_ne_zero]⟩

/-- Conversely, a compatible metric on a finite-dimensional space with `sigNeg = 1` is positive
definite on `ker η` and has positive inertia index `dim V - 1`. -/
theorem IsCompatibleMetric.posDef_ker_of_sigNeg_eq_one
    {S : LorentzianAlmostParacontactStructure V} {g : LinearMap.BilinForm ℝ V}
    (hg : S.IsCompatibleMetric g) (hsig : sigNeg g.toQuadraticMap = 1) :
    (g.restrict (LinearMap.ker S.η)).toQuadraticMap.PosDef ∧
      sigPos g.toQuadraticMap = Module.finrank ℝ V - 1 := by
  have hnonneg : ∀ u ∈ LinearMap.ker S.η, 0 ≤ g u u := by
    intro u hu; by_contra hlt; push Not at hlt
    have hortho : g.iIsOrtho (![S.ξ, u] : Fin 2 → V) := by
      rw [LinearMap.BilinForm.iIsOrtho_def]; intro i j hij; fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact (hg.apply_ξ_left u).trans (LinearMap.mem_ker.mp hu)
      · exact (hg.apply_ξ_right u).trans (LinearMap.mem_ker.mp hu)
      · exact (hij rfl).elim
    have hneg : ∀ i : Fin 2, g (![S.ξ, u] i) (![S.ξ, u] i) < 0 := fun i ↦ by
      fin_cases i
      · simp [hg.apply_ξ_ξ]
      · exact hlt
    have hcard := LinearMap.BilinForm.card_le_sigNeg_toQuadraticMap_of_iIsOrtho g hortho hneg
    rw [Fintype.card_fin, hsig] at hcard; omega
  have hpd : (g.restrict (LinearMap.ker S.η)).toQuadraticMap.PosDef := by
    rintro ⟨u, hu⟩ hu0
    refine lt_of_le_of_ne (hnonneg u hu) fun hzero ↦ ?_
    have huu : g u u = 0 := hzero.symm
    have hortho : ∀ w ∈ LinearMap.ker S.η, g u w = 0 := by
      intro w hw; by_contra huw
      set t : ℝ := -(g w w + 1) / (2 * g u w)
      have hnn := hnonneg _ (Submodule.add_mem _ (Submodule.smul_mem _ t hu) hw)
      have hexpand : g (t • u + w) (t • u + w) = 2 * t * g u w + g w w := by
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          huu, hg.apply_comm w u]; ring
      rw [hexpand] at hnn
      have hcalc : 2 * t * g u w + g w w = -1 := by dsimp only [t]; field_simp [huw]; ring
      linarith
    exact hu0 (Subtype.ext (congrArg Subtype.val
      (hg.nondegenerate_restrict_ker.1 ⟨u, hu⟩ fun ⟨w, hw⟩ ↦ hortho w hw)))
  have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate g.toQuadraticMap
    (hg.nondegenerate.toQuadraticMap (LinearMap.BilinForm.isSymm_iff_flip.mp hg.isSymm))
  rw [hsig] at hsum; have h1 := S.one_le_finrank; exact ⟨hpd, by omega⟩

end FiniteDim

end LorentzianAlmostParacontactStructure

/-! ### 2. Smooth Lorentzian Almost Paracontact Metric Manifolds -/

open TauCeti.Manifold

section Definition

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth **Lorentzian almost paracontact metric structure** `(φ, ξ, η, g)` on a
finite-dimensional smooth manifold `M`, built directly on
`ContactGeometry.LorentzianAlmostParacontactStructure` and `ContMDiffNondegenerateMetric`. -/
structure LorentzianAlmostParacontactMetricStructure where
  /-- The underlying pointwise Lorentzian almost paracontact structure at each point. -/
  toLorentzianParacontact :
    ∀ x : M, LorentzianAlmostParacontactStructure (TangentSpace I x)
  /-- The smooth symmetric nondegenerate Lorentzian metric `g`. -/
  metric : ContMDiffNondegenerateMetric (I := I) (M := M)
  /-- Lorentzian signature `(dim M - 1, 1)` everywhere on `M`. -/
  isLorentzian : IsLorentzianMetric (Module.finrank ℝ E - 1) metric
  /-- Smoothness of the characteristic (Reeb) vector field `ξ`. -/
  contMDiff_ξ : CMDiff ∞ (T% fun x : M ↦ (toLorentzianParacontact x).ξ)
  /-- Smoothness of `φ` as a section of `Hom(TM, TM)`. -/
  contMDiff_φ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x
      (toLorentzianParacontact x).φ.toContinuousLinearMap)
  /-- Metric compatibility `g(φ u, φ v) = g(u, v) + η(u) η(v)`. -/
  metric_φ_φ : ∀ (x : M) (u v : TangentSpace I x),
    metric x ((toLorentzianParacontact x).φ u) ((toLorentzianParacontact x).φ v) =
      metric x u v + (toLorentzianParacontact x).η u * (toLorentzianParacontact x).η v

end Definition

namespace LorentzianAlmostParacontactMetricStructure

section Core

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (S : LorentzianAlmostParacontactMetricStructure I M)

/-- The `(1, 1)`-tensor field `φ` at `x : M`. -/
@[expose] def φ (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  (S.toLorentzianParacontact x).φ

/-- The characteristic (Reeb) vector field `ξ`. -/
@[expose] def ξ (x : M) : TangentSpace I x := (S.toLorentzianParacontact x).ξ

/-- The characteristic `1`-form `η` at `x : M`. -/
@[expose] def η (x : M) : Module.Dual ℝ (TangentSpace I x) := (S.toLorentzianParacontact x).η

/-- Continuous-linear-map view of `φ` at `x : M`. -/
@[expose] def φCLM (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  (S.toLorentzianParacontact x).φ.toContinuousLinearMap

/-- Continuous-linear-map view of `η` at `x : M`, realized via `g(ξ, ·)`. -/
@[expose] def ηCLM (x : M) : TangentSpace I x →L[ℝ] ℝ := S.metric x (S.ξ x)

theorem φ_def (x : M) : S.φ x = (S.toLorentzianParacontact x).φ := rfl

theorem ξ_def (x : M) : S.ξ x = (S.toLorentzianParacontact x).ξ := rfl

theorem η_def (x : M) : S.η x = (S.toLorentzianParacontact x).η := rfl

theorem φCLM_def (x : M) : S.φCLM x = (S.toLorentzianParacontact x).φ.toContinuousLinearMap := rfl

theorem ηCLM_def (x : M) : S.ηCLM x = S.metric x (S.ξ x) := rfl

/-- Two Lorentzian almost paracontact metric structures with the same `(φ, ξ, η, g)` are
equal. -/
@[ext]
theorem ext {S₁ S₂ : LorentzianAlmostParacontactMetricStructure I M}
    (hφ : ∀ x u, S₁.φ x u = S₂.φ x u) (hξ : ∀ x, S₁.ξ x = S₂.ξ x)
    (hη : ∀ x u, S₁.η x u = S₂.η x u) (hg : ∀ x u v, S₁.metric x u v = S₂.metric x u v) :
    S₁ = S₂ := by
  cases S₁; cases S₂; simp only [mk.injEq]
  exact ⟨funext fun x ↦
      ContactGeometry.LorentzianAlmostParacontactStructure.ext (hφ x) (hξ x) (hη x),
    ContMDiffNondegenerateMetric.ext hg⟩

theorem isCompatibleMetric (x : M) :
    (S.toLorentzianParacontact x).IsCompatibleMetric (S.metric x).toBilinForm :=
  ⟨S.metric.symm x, S.metric.nondegenerate x, S.metric_φ_φ x⟩

@[simp, grind =] theorem φCLM_apply (x : M) (u : TangentSpace I x) : S.φCLM x u = S.φ x u := rfl

@[simp, grind =] theorem φ_apply_φ (x : M) (u : TangentSpace I x) :
    S.φ x (S.φ x u) = u + S.η x u • S.ξ x := (S.toLorentzianParacontact x).φ_apply_φ u

@[simp, grind =] theorem η_ξ (x : M) : S.η x (S.ξ x) = -1 := (S.toLorentzianParacontact x).η_ξ

@[simp, grind =] theorem φ_ξ (x : M) : S.φ x (S.ξ x) = 0 := (S.toLorentzianParacontact x).φ_ξ

@[simp, grind =] theorem η_φ (x : M) (u : TangentSpace I x) : S.η x (S.φ x u) = 0 :=
  (S.toLorentzianParacontact x).η_φ u

@[simp, grind =] theorem metric_ξ_right (x : M) (u : TangentSpace I x) :
    S.metric x u (S.ξ x) = S.η x u := (S.isCompatibleMetric x).apply_ξ_right u

@[simp, grind =] theorem metric_ξ_left (x : M) (u : TangentSpace I x) :
    S.metric x (S.ξ x) u = S.η x u := (S.isCompatibleMetric x).apply_ξ_left u

@[grind =] theorem metric_ξ_ξ (x : M) : S.metric x (S.ξ x) (S.ξ x) = -1 :=
  (S.isCompatibleMetric x).apply_ξ_ξ

theorem metric_φ_left (x : M) (u v : TangentSpace I x) :
    S.metric x (S.φ x u) v = S.metric x u (S.φ x v) :=
  (S.isCompatibleMetric x).apply_φ_left u v

theorem metric_φ_right (x : M) (u v : TangentSpace I x) :
    S.metric x u (S.φ x v) = S.metric x (S.φ x u) v :=
  (S.isCompatibleMetric x).apply_φ_right u v

theorem metric_φ_φ' (x : M) (u v : TangentSpace I x) :
    S.metric x (S.φ x u) (S.φ x v) = S.metric x u v + S.η x u * S.η x v := S.metric_φ_φ x u v

@[simp, grind =] theorem ηCLM_apply (x : M) (u : TangentSpace I x) :
    S.ηCLM x u = S.η x u := S.metric_ξ_left x u

section
include S

/-- Every nonempty Lorentzian almost paracontact metric manifold has dimension at least `1`. -/
theorem one_le_finrank [Nonempty M] : 1 ≤ Module.finrank ℝ E := by
  obtain ⟨x⟩ := ‹Nonempty M›
  let _ : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  exact (S.toLorentzianParacontact x).one_le_finrank

end

theorem signature_metric (x : M) : S.metric.signature x = (Module.finrank ℝ E - 1, 1) :=
  (isLorentzianMetric_iff (Module.finrank ℝ E - 1) S.metric).mp S.isLorentzian x

theorem isTimelikeVector_ξ (x : M) : IsTimelikeVector S.metric x (S.ξ x) := by
  rw [isTimelikeVector_iff, S.metric_ξ_ξ]; norm_num

/-- The characteristic vector field `ξ` defines a canonical global time orientation on `M`. -/
@[expose] def timeOrientation : TimeOrientation S.metric where
  timeField := ⟨S.ξ, S.contMDiff_ξ⟩
  timelike x := (isTimelikeVector_iff S.metric x (S.ξ x)).mp (S.isTimelikeVector_ξ x)

@[simp] theorem timeOrientation_apply (x : M) : S.timeOrientation x = S.ξ x := rfl

theorem contMDiff_φ_apply {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    CMDiff ∞ (T% fun x ↦ S.φ x (X x)) := S.contMDiff_φ.clm_bundle_apply hX

theorem contMDiff_ηCLM :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (S.ηCLM x)) :=
  S.metric.contMDiff.clm_bundle_apply S.contMDiff_ξ

theorem contMDiff_η_apply {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ S.η x (X x)) := by
  rw [show (fun x ↦ S.η x (X x)) = fun x ↦ S.metric x (S.ξ x) (X x) from
    funext fun x ↦ (S.metric_ξ_left x (X x)).symm]
  exact fun x ↦ by
    simpa using (contMDiffAt_totalSpace_iff.mp ((S.contMDiff_ηCLM x).clm_bundle_apply (hX x))).2

theorem mdifferentiableAt_ξ (x : M) : MDiffAt (T% S.ξ) x :=
  S.contMDiff_ξ.contMDiffAt.mdifferentiableAt (by simp)

theorem mdifferentiableAt_φ (x : M) :
    MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (S.φCLM y)) x :=
  (S.contMDiff_φ x).mdifferentiableAt (by simp)

theorem mdifferentiableAt_φ_apply {Y : Π x : M, TangentSpace I x} {x : M}
    (hY : MDiffAt (T% Y) x) : MDiffAt (T% fun y ↦ S.φ y (Y y)) x :=
  (S.mdifferentiableAt_φ x).clm_bundle_apply hY

theorem mdifferentiableAt_η_apply {Y : Π x : M, TangentSpace I x} {x : M}
    (hY : MDiffAt (T% Y) x) : MDiffAt (fun y ↦ S.η y (Y y)) x := by
  rw [show (fun y ↦ S.η y (Y y)) = fun y ↦ S.metric y (S.ξ y) (Y y) from
    funext fun y ↦ (S.metric_ξ_left y (Y y)).symm]
  exact S.metric.mdifferentiableAt_apply (by simp) (S.mdifferentiableAt_ξ x) hY

/-! #### Levi-Civita Connection and Covariant Derivatives -/

/-- The Levi-Civita connection `∇` of the Lorentzian metric `S.metric`. -/
@[expose] def cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x) :=
  S.metric.leviCivitaConnection

theorem cov_def : S.cov = S.metric.leviCivitaConnection := rfl

theorem isLeviCivitaConnection : S.metric.IsLeviCivitaConnection S.cov :=
  S.metric.isLeviCivitaConnection_leviCivitaConnection

theorem isMetricCompatible : S.metric.IsMetricCompatible S.cov :=
  S.isLeviCivitaConnection.isMetricCompatible

instance instContMDiffCovariantDerivative : ContMDiffCovariantDerivative S.cov ∞ :=
  S.isLeviCivitaConnection.contMDiffCovariantDerivative le_rfl

/-- The covariant derivative `(∇_u φ)(Y) = ∇_u (φ Y) - φ (∇_u Y)` under `S.cov`. -/
@[expose] def covDerivPhi (Y : Π y : M, TangentSpace I y) (x : M) (u : TangentSpace I x) :
    TangentSpace I x :=
  S.cov (fun y ↦ S.φ y (Y y)) x u - S.φ x (S.cov Y x u)

theorem covDerivPhi_def (Y : Π y : M, TangentSpace I y) (x : M) (u : TangentSpace I x) :
    S.covDerivPhi Y x u = S.cov (fun y ↦ S.φ y (Y y)) x u - S.φ x (S.cov Y x u) := rfl

/-- The covariant derivative `(∇_u η)(Y) = u(η Y) - η(∇_u Y)` under `S.cov`. -/
@[expose] def covDerivEta (Y : Π y : M, TangentSpace I y) (x : M) (u : TangentSpace I x) : ℝ :=
  mvfderiv I (fun y ↦ S.η y (Y y)) x u - S.η x (S.cov Y x u)

theorem covDerivEta_def (Y : Π y : M, TangentSpace I y) (x : M) (u : TangentSpace I x) :
    S.covDerivEta Y x u = mvfderiv I (fun y ↦ S.η y (Y y)) x u - S.η x (S.cov Y x u) := rfl

/-- Twice the exterior derivative `2 dη(X, Y) = X(η Y) - Y(η X) - η([X, Y])`. -/
@[expose] def twoDEta (X Y : Π y : M, TangentSpace I y) (x : M) : ℝ :=
  mvfderiv I (fun y ↦ S.η y (Y y)) x (X x) -
    mvfderiv I (fun y ↦ S.η y (X y)) x (Y x) - S.η x (mlieBracket I X Y x)

theorem twoDEta_def (X Y : Π y : M, TangentSpace I y) (x : M) :
    S.twoDEta X Y x = mvfderiv I (fun y ↦ S.η y (Y y)) x (X x) -
      mvfderiv I (fun y ↦ S.η y (X y)) x (Y x) - S.η x (mlieBracket I X Y x) := rfl

/-- Evaluating `covDerivPhi` on `ξ` yields `(∇_u φ)(ξ) = -φ(∇_u ξ)`. -/
@[simp, grind =] theorem covDerivPhi_ξ (x : M) (u : TangentSpace I x) :
    S.covDerivPhi S.ξ x u = -S.φ x (S.cov S.ξ x u) := by
  have hzero : (fun y ↦ S.φ y (S.ξ y)) = 0 := funext S.φ_ξ
  rw [covDerivPhi_def, hzero, S.cov.zero, Pi.zero_apply, zero_apply, zero_sub]

/-- Metric compatibility identity `(∇_u η)(Y) = g(∇_u ξ, Y)` for differentiable `Y`. -/
theorem covDerivEta_eq_metric_cov_ξ {Y : Π y : M, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    S.covDerivEta Y x u = S.metric x (S.cov S.ξ x u) (Y x) := by
  have hm := S.isMetricCompatible.mvfderiv_eq (S.mdifferentiableAt_ξ x) hY u
  have hfun : (fun y ↦ S.η y (Y y)) = fun y ↦ S.metric y (S.ξ y) (Y y) :=
    funext fun y ↦ (S.metric_ξ_left y (Y y)).symm
  rw [covDerivEta_def, hfun, hm, S.metric_ξ_left, add_sub_cancel_right]

/-- Since `g(ξ, ξ) = -1`, `∇_u ξ` is `g`-orthogonal to `ξ`: `g(∇_u ξ, ξ) = 0`. -/
@[grind =] theorem metric_cov_ξ_ξ_eq_zero (x : M) (u : TangentSpace I x) :
    S.metric x (S.cov S.ξ x u) (S.ξ x) = 0 := by
  have hm := S.isMetricCompatible.mvfderiv_eq (S.mdifferentiableAt_ξ x)
    (S.mdifferentiableAt_ξ x) u
  have hc : (fun y ↦ S.metric y (S.ξ y) (S.ξ y)) = fun _ ↦ (-1 : ℝ) := funext S.metric_ξ_ξ
  rw [hc, mvfderiv_const, zero_apply, S.metric.apply_comm x (S.ξ x)] at hm
  linarith

/-- Consequently `η(∇_u ξ) = 0`. -/
@[simp, grind =] theorem η_cov_ξ (x : M) (u : TangentSpace I x) :
    S.η x (S.cov S.ξ x u) = 0 := by
  rw [← S.metric_ξ_right, S.metric_cov_ξ_ξ_eq_zero]

private theorem cov_torsion_free {U V : Π y : M, TangentSpace I y} {y : M}
    (hU : MDiffAt (T% U) y) (hV : MDiffAt (T% V) y) :
    S.cov V y (U y) - S.cov U y (V y) = mlieBracket I U V y :=
  (S.cov.torsion_eq_zero_iff.mp S.isLeviCivitaConnection.torsion) hU hV

/-- Torsion-free expression `2 dη(X, Y) = (∇_X η)(Y) - (∇_Y η)(X)`. -/
theorem twoDEta_eq_covDerivEta {X Y : Π y : M, TangentSpace I y} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    S.twoDEta X Y x = S.covDerivEta Y x (X x) - S.covDerivEta X x (Y x) := by
  rw [twoDEta_def, ← S.cov_torsion_free hX hY, map_sub, covDerivEta_def, covDerivEta_def]; ring

theorem covDerivPhi_add_right {Y Z : Π y : M, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) (u : TangentSpace I x) :
    S.covDerivPhi (Y + Z) x u = S.covDerivPhi Y x u + S.covDerivPhi Z x u := by
  have hφ : (fun y ↦ S.φ y ((Y + Z) y)) = (fun y ↦ S.φ y (Y y)) + (fun y ↦ S.φ y (Z y)) :=
    funext fun y ↦ map_add (S.φ y) (Y y) (Z y)
  have hcov := S.cov.isCovariantDerivativeOnUniv
  rw [covDerivPhi_def, hφ, hcov.add (S.mdifferentiableAt_φ_apply hY)
      (S.mdifferentiableAt_φ_apply hZ), hcov.add hY hZ, add_apply, add_apply, map_add,
    covDerivPhi_def, covDerivPhi_def]
  abel

theorem covDerivPhi_smul_right {f : M → ℝ} {Y : Π y : M, TangentSpace I y} {x : M}
    (hf : MDiffAt f x) (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    S.covDerivPhi (f • Y) x u = f x • S.covDerivPhi Y x u := by
  have hφ : (fun y ↦ S.φ y ((f • Y) y)) = f • (fun y ↦ S.φ y (Y y)) :=
    funext fun y ↦ map_smul (S.φ y) (f y) (Y y)
  rw [covDerivPhi_def, hφ,
    S.cov.isCovariantDerivativeOnUniv.leibniz_apply (S.mdifferentiableAt_φ_apply hY) hf u,
    S.cov.isCovariantDerivativeOnUniv.leibniz_apply hY hf u,
    map_add, map_smul, map_smul, covDerivPhi_def, smul_sub]
  abel

/-! ### 3. `(LCS)_n`-Manifolds and LP-Cosymplectic Manifolds -/

/-- A smooth Lorentzian almost paracontact metric manifold `(M, φ, ξ, η, g)` is an
**`(LCS)_n`-manifold** with smooth nowhere-vanishing structure function `α : M → ℝ` if
`∇_u ξ = α φ u` and `g(∇_u ξ, v) = α (g(u, v) + η(u) η(v))` everywhere on `M`. -/
structure IsLCSManifold (α : M → ℝ) : Prop where
  /-- Smoothness of the structure function `α`. -/
  contMDiff_α : ContMDiff I 𝓘(ℝ) ∞ α
  /-- Nowhere-vanishing of `α`. -/
  α_ne_zero : ∀ x : M, α x ≠ 0
  /-- Characteristic covariant derivative `∇_u ξ = α(x) φ_x(u)`. -/
  cov_ξ_eq : ∀ (x : M) (u : TangentSpace I x), S.cov S.ξ x u = α x • S.φ x u
  /-- Concircular metric identity `g(∇_u ξ, v) = α(x) (g(u, v) + η(u) η(v))`. -/
  covDerivEta_eq : ∀ (x : M) (u v : TangentSpace I x),
    S.metric x (S.cov S.ξ x u) v = α x * (S.metric x u v + S.η x u * S.η x v)

theorem isLCSManifold_def (α : M → ℝ) :
    S.IsLCSManifold α ↔
      ContMDiff I 𝓘(ℝ) ∞ α ∧ (∀ x : M, α x ≠ 0) ∧
        (∀ (x : M) (u : TangentSpace I x), S.cov S.ξ x u = α x • S.φ x u) ∧
        (∀ (x : M) (u v : TangentSpace I x),
          S.metric x (S.cov S.ξ x u) v = α x * (S.metric x u v + S.η x u * S.η x v)) :=
  ⟨fun h ↦ ⟨h.contMDiff_α, h.α_ne_zero, h.cov_ξ_eq, h.covDerivEta_eq⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1,
      h2, h3, h4⟩⟩

@[simp, grind =] theorem isLCSManifold_iff (α : M → ℝ) :
    S.IsLCSManifold α ↔
      ContMDiff I 𝓘(ℝ) ∞ α ∧ (∀ x : M, α x ≠ 0) ∧
        (∀ (x : M) (u : TangentSpace I x), S.cov S.ξ x u = α x • S.φ x u) ∧
        (∀ (x : M) (u v : TangentSpace I x),
          S.metric x (S.cov S.ξ x u) v = α x * (S.metric x u v + S.η x u * S.η x v)) :=
  S.isLCSManifold_def α

/-- Sufficient criterion for `IsLCSManifold`: if `φ = id + η ⊗ ξ`, `∇_u ξ = α φ u`, and
`α` is smooth and nowhere-vanishing, then `S` is an `(LCS)_n`-manifold with function `α`. -/
theorem isLCSManifold_of_φ_eq_of_cov_ξ_eq {α : M → ℝ}
    (hα : ContMDiff I 𝓘(ℝ) ∞ α) (hα0 : ∀ x : M, α x ≠ 0)
    (hφ : ∀ (x : M) (u : TangentSpace I x), S.φ x u = u + S.η x u • S.ξ x)
    (hξ : ∀ (x : M) (u : TangentSpace I x), S.cov S.ξ x u = α x • S.φ x u) :
    S.IsLCSManifold α where
  contMDiff_α := hα
  α_ne_zero := hα0
  cov_ξ_eq := hξ
  covDerivEta_eq x u v := by
    rw [hξ x u, hφ x u, map_smul, map_add, map_smul, smul_apply, add_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, S.metric_ξ_left]

namespace IsLCSManifold

variable {S} {α : M → ℝ}

/-- On an `(LCS)_n`-manifold, `∇_u ξ = α (u + η(u) ξ)`. -/
theorem cov_ξ_eq_add_η_smul_ξ (h : S.IsLCSManifold α) (x : M) (u : TangentSpace I x) :
    S.cov S.ξ x u = α x • (u + S.η x u • S.ξ x) := by
  rw [← sub_eq_zero]
  refine (S.metric.nondegenerate x).1 _ fun v ↦ ?_
  simp only [ContinuousLinearMap.toBilinForm_apply, map_sub, LinearMap.sub_apply]
  rw [h.covDerivEta_eq x u v, map_smul, map_add, map_smul, smul_apply, add_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, S.metric_ξ_left, sub_self]

/-- **Structure theorem for `(LCS)_n`-manifolds**: on every `(LCS)_n`-manifold, `φ` is forced
to equal the canonical horizontal reflection-projection `u ↦ u + η(u) ξ`. -/
theorem φ_eq_add_η_smul_ξ (h : S.IsLCSManifold α) (x : M) (u : TangentSpace I x) :
    S.φ x u = u + S.η x u • S.ξ x :=
  smul_right_injective (TangentSpace I x) (h.α_ne_zero x)
    ((h.cov_ξ_eq x u).symm.trans (h.cov_ξ_eq_add_η_smul_ξ x u))

/-- **Covariant derivative of `φ` on an `(LCS)_n`-manifold**:
`(∇_u φ) Y = α (g(u, Y) ξ + 2 η(u) η(Y) ξ + η(Y) u)`. -/
theorem covDerivPhi_eq (h : S.IsLCSManifold α) {Y : Π y : M, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    S.covDerivPhi Y x u =
      α x • (S.metric x u (Y x) • S.ξ x + (2 * S.η x u * S.η x (Y x)) • S.ξ x +
        S.η x (Y x) • u) := by
  have hfun : (fun y ↦ S.φ y (Y y)) = Y + (fun y ↦ S.η y (Y y)) • S.ξ :=
    funext fun y ↦ h.φ_eq_add_η_smul_ξ y (Y y)
  have hηYd : MDiffAt (fun y ↦ S.η y (Y y)) x := S.mdifferentiableAt_η_apply hY
  have hcov := S.cov.isCovariantDerivativeOnUniv
  rw [covDerivPhi_def, hfun, hcov.add hY (hηYd.smul_section (S.mdifferentiableAt_ξ x)),
    add_apply, hcov.leibniz_apply (S.mdifferentiableAt_ξ x) hηYd u,
    h.φ_eq_add_η_smul_ξ x (S.cov Y x u)]
  have hderiv : mvfderiv I (fun y ↦ S.η y (Y y)) x u =
      α x * (S.metric x u (Y x) + S.η x u * S.η x (Y x)) + S.η x (S.cov Y x u) := by
    have hc := S.covDerivEta_eq_metric_cov_ξ hY u
    rw [covDerivEta_def, h.covDerivEta_eq x u (Y x)] at hc
    linarith
  rw [hderiv, h.cov_ξ_eq_add_η_smul_ξ x u]
  module

/-- On every `(LCS)_n`-manifold, the characteristic `1`-form `η` is closed (`2 dη = 0`). -/
theorem twoDEta_eq_zero (h : S.IsLCSManifold α) {X Y : Π y : M, TangentSpace I y} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) : S.twoDEta X Y x = 0 := by
  rw [S.twoDEta_eq_covDerivEta hX hY, S.covDerivEta_eq_metric_cov_ξ hY,
    S.covDerivEta_eq_metric_cov_ξ hX, h.covDerivEta_eq, h.covDerivEta_eq,
    S.metric.apply_comm x (Y x) (X x)]
  ring

/-- **Reeb curvature formula on an `(LCS)_n`-manifold**:
`R(u, v) ξ = dα(u)(v + η(v) ξ) - dα(v)(u + η(u) ξ) + α² (η(v) u - η(u) v)`. -/
theorem curvatureTensor_ξ_right [T2Space M] (h : S.IsLCSManifold α) (x : M)
    (u v : TangentSpace I x) :
    S.cov.curvatureTensor x u v (S.ξ x) =
      mvfderiv I α x u • (v + S.η x v • S.ξ x) - mvfderiv I α x v • (u + S.η x u • S.ξ x) +
        (α x ^ 2) • (S.η x v • u - S.η x u • v) := by
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have hXd : MDiffAt (T% X) x := hX.mdifferentiable (by simp) x
  have hYd : MDiffAt (T% Y) x := hY.mdifferentiable (by simp) x
  have hαd : MDiffAt α x := (h.contMDiff_α.contMDiffAt (x := x)).mdifferentiableAt (by simp)
  have hξs : CMDiff ∞ (T% S.ξ) := S.contMDiff_ξ
  have htor : S.cov Y x (X x) - S.cov X x (Y x) = mlieBracket I X Y x :=
    S.cov_torsion_free hXd hYd
  have hcov_sec (Z : Π y : M, TangentSpace I y) :
      (fun y ↦ S.cov S.ξ y (Z y)) = α • (Z + (fun y ↦ S.η y (Z y)) • S.ξ) :=
    funext fun y ↦ h.cov_ξ_eq_add_η_smul_ξ y (Z y)
  have hcov_apply {Z W : Π y : M, TangentSpace I y} (hZ : CMDiff ∞ (T% Z))
      (hW : CMDiff ∞ (T% W)) :
      S.cov (fun y ↦ S.cov S.ξ y (Z y)) x (W x) =
        mvfderiv I α x (W x) • (Z x + S.η x (Z x) • S.ξ x) +
          α x • (S.cov Z x (W x) +
            (α x * (S.metric x (W x) (Z x) + S.η x (W x) * S.η x (Z x)) +
              S.η x (S.cov Z x (W x))) • S.ξ x +
            S.η x (Z x) • (α x • (W x + S.η x (W x) • S.ξ x))) := by
    have hZd : MDiffAt (T% Z) x := hZ.mdifferentiable (by simp) x
    have hηZs : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ S.η y (Z y)) := S.contMDiff_η_apply hZ
    have hηZd : MDiffAt (fun y ↦ S.η y (Z y)) x := hηZs.mdifferentiable (by simp) x
    have hZadd : MDiffAt (T% (Z + (fun y ↦ S.η y (Z y)) • S.ξ)) x :=
      (hZ.add_section (hηZs.smul_section hξs)).mdifferentiable (by simp) x
    have hderiv : mvfderiv I (fun y ↦ S.η y (Z y)) x (W x) =
        α x * (S.metric x (W x) (Z x) + S.η x (W x) * S.η x (Z x)) +
          S.η x (S.cov Z x (W x)) := by
      have hc := S.covDerivEta_eq_metric_cov_ξ hZd (W x)
      rw [covDerivEta_def, h.covDerivEta_eq x (W x) (Z x)] at hc; linarith
    rw [hcov_sec Z, S.cov.isCovariantDerivativeOnUniv.leibniz_apply hZadd hαd (W x),
      S.cov.isCovariantDerivativeOnUniv.add hZd (hηZd.smul_section (S.mdifferentiableAt_ξ x))
        (Set.mem_univ x), add_apply,
      S.cov.isCovariantDerivativeOnUniv.leibniz_apply (S.mdifferentiableAt_ξ x) hηZd (W x),
      hderiv, h.cov_ξ_eq_add_η_smul_ξ x (W x)]
    simp only [Pi.add_apply, Pi.smul_apply']
    module
  rw [S.cov.curvatureTensor_apply x hX hY hξs, S.cov.curvatureOperator_apply,
    hcov_apply hY hX, hcov_apply hX hY, h.cov_ξ_eq_add_η_smul_ξ x (mlieBracket I X Y x),
    ← htor, map_sub, S.metric.apply_comm x (Y x) (X x)]
  module

end IsLCSManifold

/-- A smooth Lorentzian almost paracontact metric manifold `(M, φ, ξ, η, g)` is
**LP-cosymplectic** if `∇ φ = 0` and `∇ ξ = 0` everywhere on `M`. -/
@[expose] def IsLPCosymplectic : Prop :=
  (∀ (Y : Π y : M, TangentSpace I y) (x : M) (u : TangentSpace I x),
    MDiffAt (T% Y) x → S.covDerivPhi Y x u = 0) ∧
  (∀ (x : M) (u : TangentSpace I x), S.cov S.ξ x u = 0)

theorem isLPCosymplectic_def :
    S.IsLPCosymplectic ↔
      (∀ (Y : Π y : M, TangentSpace I y) (x : M) (u : TangentSpace I x),
        MDiffAt (T% Y) x → S.covDerivPhi Y x u = 0) ∧
      (∀ (x : M) (u : TangentSpace I x), S.cov S.ξ x u = 0) :=
  Iff.rfl

@[simp, grind =] theorem isLPCosymplectic_iff :
    S.IsLPCosymplectic ↔
      (∀ (Y : Π y : M, TangentSpace I y) (x : M) (u : TangentSpace I x),
        MDiffAt (T% Y) x → S.covDerivPhi Y x u = 0) ∧
      (∀ (x : M) (u : TangentSpace I x), S.cov S.ξ x u = 0) :=
  Iff.rfl

/-- Parallelism of `φ` alone (`∇ φ = 0`) forces `∇ ξ = 0`, hence characterizes LP-cosymplectic
manifolds. -/
theorem isLPCosymplectic_iff_covDerivPhi_eq_zero :
    S.IsLPCosymplectic ↔
      ∀ (Y : Π y : M, TangentSpace I y) (x : M) (u : TangentSpace I x),
        MDiffAt (T% Y) x → S.covDerivPhi Y x u = 0 := by
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun x u ↦ ?_⟩⟩
  have h0 := congrArg (S.φ x) (h S.ξ x u (S.mdifferentiableAt_ξ x))
  rw [S.covDerivPhi_ξ, map_neg, S.φ_apply_φ, S.η_cov_ξ, zero_smul, add_zero, map_zero,
    neg_eq_zero] at h0
  exact h0

namespace IsLPCosymplectic

variable {S}

theorem covDerivPhi_eq_zero (h : S.IsLPCosymplectic) {Y : Π y : M, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) : S.covDerivPhi Y x u = 0 := h.1 Y x u hY

theorem cov_ξ_eq_zero (h : S.IsLPCosymplectic) (x : M) (u : TangentSpace I x) :
    S.cov S.ξ x u = 0 := h.2 x u

theorem covDerivEta_eq_zero (h : S.IsLPCosymplectic) {Y : Π y : M, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) : S.covDerivEta Y x u = 0 := by
  rw [S.covDerivEta_eq_metric_cov_ξ hY u, h.cov_ξ_eq_zero, map_zero, zero_apply]

theorem twoDEta_eq_zero (h : S.IsLPCosymplectic) {X Y : Π y : M, TangentSpace I y} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) : S.twoDEta X Y x = 0 := by
  rw [S.twoDEta_eq_covDerivEta hX hY, h.covDerivEta_eq_zero hY, h.covDerivEta_eq_zero hX,
    sub_self]

/-- In dimension `dim M ≥ 2`, an LP-cosymplectic manifold cannot be an `(LCS)_n`-manifold for
any nowhere-vanishing `α`. (Note: in dimension `1`, `φ = 0` identically, so both classes
coincide.) -/
theorem not_isLCSManifold [Nonempty M] (hdim : 2 ≤ Module.finrank ℝ E)
    (hcos : S.IsLPCosymplectic) (α : M → ℝ) : ¬ S.IsLCSManifold α := by
  intro hlcs
  obtain ⟨x⟩ := ‹Nonempty M›
  let _ : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker (S.η x)) := by
    change 0 < Module.finrank ℝ (LinearMap.ker (S.toLorentzianParacontact x).η)
    rw [(S.toLorentzianParacontact x).finrank_ker_η]; exact Nat.sub_pos_of_lt hdim
  have : Nontrivial (LinearMap.ker (S.η x)) := Module.nontrivial_of_finrank_pos (R := ℝ) hker_pos
  obtain ⟨⟨u, hu⟩, hu0⟩ := exists_ne (0 : LinearMap.ker (S.η x))
  have hcov := hlcs.cov_ξ_eq_add_η_smul_ξ x u
  rw [hcos.cov_ξ_eq_zero x u, LinearMap.mem_ker.mp hu, zero_smul, add_zero, eq_comm,
    smul_eq_zero] at hcov
  exact hcov.elim (hlcs.α_ne_zero x) fun hu_eq ↦ hu0 (Subtype.ext hu_eq)

end IsLPCosymplectic

end Core

end LorentzianAlmostParacontactMetricStructure

/-! ### 4. Curved `3`-Dimensional Warped-Product `(LCS)_3`-Witness -/

section Warped3Witness

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- The generating endomorphism `-id` on `EuclideanSpace ℝ (Fin 2)` realizing the warped
product `ℝ ×_{e^t} ℝ²` as the solvable Lie group `SemidirectProdR (-id)`. -/
def warped3Op : E2 →L[ℝ] E2 := -ContinuousLinearMap.id ℝ E2

/-- Underlying manifold `ℝ² × ℝ` of the curved `3`-dimensional warped-product `(LCS)_3`-space
with metric `-dt² + e^{2t}(dx² + dy²)`. -/
abbrev Warped3Space : Type := TauCeti.SemidirectProdR warped3Op

private def warped3Bilin : (E2 × ℝ) →L[ℝ] (E2 × ℝ) →L[ℝ] ℝ :=
  TauCeti.SemidirectProdR.blockBilin (TauCeti.SemidirectProdR.diagSignBilin ![1, 1]) (-1)

private theorem warped3Bilin_apply (a b : E2 × ℝ) :
    warped3Bilin a b = a.1 0 * b.1 0 + a.1 1 * b.1 1 - a.2 * b.2 := by
  simp only [warped3Bilin, TauCeti.SemidirectProdR.blockBilin_apply,
    TauCeti.SemidirectProdR.diagSignBilin_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

private theorem warped3Bilin_isSymm : warped3Bilin.toBilinForm.IsSymm :=
  TauCeti.SemidirectProdR.isSymm_blockBilin
    (TauCeti.SemidirectProdR.isSymm_diagSignBilin ![1, 1]) (-1)

private theorem warped3Bilin_nondegenerate : warped3Bilin.toBilinForm.Nondegenerate :=
  TauCeti.SemidirectProdR.nondegenerate_blockBilin
    (TauCeti.SemidirectProdR.nondegenerate_diagSignBilin fun i ↦ by fin_cases i <;> norm_num)
    (by norm_num)

/-- Smooth Lorentzian warped-product metric `-dt² + e^{2t}(dx² + dy²)` on `Warped3Space`. -/
def warped3Metric :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E2 × ℝ)) (M := Warped3Space) :=
  TauCeti.SemidirectProdR.leftInvariantMetric warped3Op warped3Bilin
    warped3Bilin_isSymm warped3Bilin_nondegenerate

private theorem expOp_warped3Op (t : ℝ) :
    TauCeti.SemidirectProdR.expOp warped3Op (-t) =
      Real.exp t • ContinuousLinearMap.id ℝ E2 := by
  rw [TauCeti.SemidirectProdR.expOp_def, warped3Op, smul_neg, neg_smul, neg_neg]
  have halg : t • (1 : E2 →L[ℝ] E2) = algebraMap ℝ (E2 →L[ℝ] E2) t :=
    (Algebra.algebraMap_eq_smul_one t).symm
  change NormedSpace.exp (t • (1 : E2 →L[ℝ] E2)) = _
  rw [halg, ← NormedSpace.algebraMap_exp_comm t, Real.exp_eq_exp_ℝ,
    Algebra.algebraMap_eq_smul_one]
  rfl

private theorem expOp_warped3Op_pos (t : ℝ) :
    TauCeti.SemidirectProdR.expOp warped3Op t = Real.exp (-t) • ContinuousLinearMap.id ℝ E2 := by
  simpa [neg_neg] using expOp_warped3Op (-t)

/-- Explicit global coordinate formula for `warped3Metric`:
`g_{(x, y, t)}((u₀, u₁, u₂), (v₀, v₁, v₂)) = e^{2t}(u₀ v₀ + u₁ v₁) - u₂ v₂`. -/
theorem warped3Metric_apply (p : Warped3Space) (u v : TangentSpace 𝓘(ℝ, E2 × ℝ) p) :
    let u' := tangentSpaceCastModel 𝓘(ℝ, E2 × ℝ) p u
    let v' := tangentSpaceCastModel 𝓘(ℝ, E2 × ℝ) p v
    warped3Metric p u v =
      Real.exp (2 * p.vert) * (u'.1 0 * v'.1 0 + u'.1 1 * v'.1 1) - u'.2 * v'.2 := by
  dsimp only
  rw [warped3Metric, TauCeti.SemidirectProdR.leftInvariantMetric_apply, expOp_warped3Op,
    warped3Bilin_apply]
  simp only [smul_apply, ContinuousLinearMap.id_apply, PiLp.smul_apply, smul_eq_mul]
  rw [show Real.exp (2 * p.vert) = Real.exp p.vert * Real.exp p.vert by rw [two_mul, Real.exp_add]]
  ring

private def warped3PhiCLM : (E2 × ℝ) →L[ℝ] (E2 × ℝ) :=
  (ContinuousLinearMap.inl ℝ E2 ℝ).comp (ContinuousLinearMap.fst ℝ E2 ℝ)

private def warped3EtaCLM : (E2 × ℝ) →L[ℝ] ℝ := -(ContinuousLinearMap.snd ℝ E2 ℝ)

private theorem warped3EtaCLM_apply (v : E2 × ℝ) : warped3EtaCLM v = -v.2 := rfl

private def warped3Pointwise (p : Warped3Space) :
    ContactGeometry.LorentzianAlmostParacontactStructure (TangentSpace 𝓘(ℝ, E2 × ℝ) p) where
  φ := (tangentSpaceCastModel 𝓘(ℝ, E2 × ℝ) p).symm.toLinearMap ∘ₗ
    warped3PhiCLM.toLinearMap ∘ₗ (tangentSpaceCastModel 𝓘(ℝ, E2 × ℝ) p).toLinearMap
  ξ := mulInvariantVectorField (TauCeti.SemidirectProdR.reebLie warped3Op) p
  η := warped3EtaCLM.toLinearMap ∘ₗ (tangentSpaceCastModel 𝓘(ℝ, E2 × ℝ) p).toLinearMap
  η_ξ := by
    change warped3EtaCLM (tangentSpaceCastModel 𝓘(ℝ, E2 × ℝ) p
      (mulInvariantVectorField (TauCeti.SemidirectProdR.reebLie warped3Op) p)) = -1
    rw [TauCeti.SemidirectProdR.reebLie_def,
      TauCeti.SemidirectProdR.tangentSpaceCastModel_mulInvariantVectorField_ofProd,
      warped3EtaCLM_apply]
  φ_apply_φ v := by
    apply (tangentSpaceCastModel 𝓘(ℝ, E2 × ℝ) p).injective
    have hφ : ∀ w : TangentSpace 𝓘(ℝ, E2 × ℝ) p,
        tangentSpaceCastModel 𝓘(ℝ, E2 × ℝ) p
          (((tangentSpaceCastModel 𝓘(ℝ, E2 × ℝ) p).symm.toLinearMap ∘ₗ
            warped3PhiCLM.toLinearMap ∘ₗ (tangentSpaceCastModel 𝓘(ℝ, E2 × ℝ) p).toLinearMap) w) =
          ((tangentSpaceCastModel 𝓘(ℝ, E2 × ℝ) p w).1, 0) :=
      fun w ↦ (tangentSpaceCastModel 𝓘(ℝ, E2 × ℝ) p).apply_symm_apply _
    rw [hφ, hφ, map_add, map_smul]
    change _ = _ + (-((tangentSpaceCastModel 𝓘(ℝ, E2 × ℝ) p v).2)) •
      tangentSpaceCastModel 𝓘(ℝ, E2 × ℝ) p
        (mulInvariantVectorField (TauCeti.SemidirectProdR.reebLie warped3Op) p)
    rw [TauCeti.SemidirectProdR.reebLie_def,
      TauCeti.SemidirectProdR.tangentSpaceCastModel_mulInvariantVectorField_ofProd]
    exact Prod.ext (by simp) (by simp)

@[simp] private theorem warped3Pointwise_φ (p : Warped3Space) (v : TangentSpace 𝓘(ℝ, E2 × ℝ) p) :
    tangentSpaceCastModel 𝓘(ℝ, E2 × ℝ) p ((warped3Pointwise p).φ v) =
      ((tangentSpaceCastModel 𝓘(ℝ, E2 × ℝ) p v).1, 0) :=
  (tangentSpaceCastModel 𝓘(ℝ, E2 × ℝ) p).apply_symm_apply _

@[simp] private theorem warped3Pointwise_η (p : Warped3Space) (v : TangentSpace 𝓘(ℝ, E2 × ℝ) p) :
    (warped3Pointwise p).η v = -(tangentSpaceCastModel 𝓘(ℝ, E2 × ℝ) p v).2 := rfl

@[simp] private theorem warped3Pointwise_ξ (p : Warped3Space) :
    tangentSpaceCastModel 𝓘(ℝ, E2 × ℝ) p (warped3Pointwise p).ξ = (0, 1) := by
  change tangentSpaceCastModel 𝓘(ℝ, E2 × ℝ) p
    (mulInvariantVectorField (TauCeti.SemidirectProdR.reebLie warped3Op) p) = (0, 1)
  rw [TauCeti.SemidirectProdR.reebLie_def,
    TauCeti.SemidirectProdR.tangentSpaceCastModel_mulInvariantVectorField_ofProd]; simp

private theorem warped3Pointwise_φ_eq (p : Warped3Space) (u : TangentSpace 𝓘(ℝ, E2 × ℝ) p) :
    (warped3Pointwise p).φ u = u + (warped3Pointwise p).η u • (warped3Pointwise p).ξ := by
  apply (tangentSpaceCastModel 𝓘(ℝ, E2 × ℝ) p).injective
  rw [warped3Pointwise_φ, map_add, map_smul, warped3Pointwise_η, warped3Pointwise_ξ]
  exact Prod.ext (by simp) (by simp)

private theorem warped3Metric_φ_φ (p : Warped3Space) (u v : TangentSpace 𝓘(ℝ, E2 × ℝ) p) :
    warped3Metric p ((warped3Pointwise p).φ u) ((warped3Pointwise p).φ v) =
      warped3Metric p u v + (warped3Pointwise p).η u * (warped3Pointwise p).η v := by
  simp only [warped3Metric_apply, warped3Pointwise_φ, warped3Pointwise_η]; ring

/-- Signature `(2, 1)` of `warped3Metric` everywhere on `Warped3Space`. -/
theorem isLorentzianMetric_warped3Metric : IsLorentzianMetric 2 warped3Metric := by
  refine isLorentzianMetric_of_signature_eq (x₀ := (1 : Warped3Space)) ?_
  let S₁ := warped3Pointwise (1 : Warped3Space)
  let g₁ := (warped3Metric (1 : Warped3Space)).toBilinForm
  have hcompat_sig := S₁.isCompatibleMetric_and_signature_of_posDef_ker (g := g₁)
    (warped3Metric.symm 1) (fun u v ↦ warped3Metric_φ_φ 1 u v) (by
      rintro ⟨u, hu⟩ hu0
      have hηu : (tangentSpaceCastModel 𝓘(ℝ, E2 × ℝ) (1 : Warped3Space) u).2 = 0 := by
        have hm := LinearMap.mem_ker.mp hu; rw [warped3Pointwise_η] at hm; linarith
      change 0 < warped3Metric (1 : Warped3Space) u u
      rw [warped3Metric_apply]
      simp only [TauCeti.SemidirectProdR.vert_one, mul_zero, Real.exp_zero, one_mul, hηu,
        mul_zero, sub_zero]
      have hu1 : (tangentSpaceCastModel 𝓘(ℝ, E2 × ℝ) (1 : Warped3Space) u).1 ≠ 0 := by
        intro hzero; apply hu0; apply Subtype.ext; change u = 0
        apply (tangentSpaceCastModel 𝓘(ℝ, E2 × ℝ) (1 : Warped3Space)).injective
        rw [map_zero]; exact Prod.ext hzero hηu
      have h01 : (tangentSpaceCastModel 𝓘(ℝ, E2 × ℝ) (1 : Warped3Space) u).1 0 ≠ 0 ∨
          (tangentSpaceCastModel 𝓘(ℝ, E2 × ℝ) (1 : Warped3Space) u).1 1 ≠ 0 := by
        by_contra h; push Not at h; apply hu1; ext i; fin_cases i <;> [exact h.1; exact h.2]
      rcases h01 with h₀ | h₁
      · nlinarith [mul_self_pos.mpr h₀,
          sq_nonneg ((tangentSpaceCastModel 𝓘(ℝ, E2 × ℝ) (1 : Warped3Space) u).1 1)]
      · nlinarith [mul_self_pos.mpr h₁,
          sq_nonneg ((tangentSpaceCastModel 𝓘(ℝ, E2 × ℝ) (1 : Warped3Space) u).1 0)])
  have hfin : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E2 × ℝ) (1 : Warped3Space)) = 3 := by
    change Module.finrank ℝ (E2 × ℝ) = 3
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
  refine Prod.ext ?_ ?_
  · rw [ContMDiffNondegenerateMetric.signature_fst]; change sigPos g₁.toQuadraticMap = 2
    rw [hcompat_sig.2.1, hfin]
  · rw [ContMDiffNondegenerateMetric.signature_snd]; change sigNeg g₁.toQuadraticMap = 1
    exact hcompat_sig.2.2

/-- The curved `3`-dimensional warped-product `(LCS)_3`-manifold
`(ℝ² × ℝ, -dt² + e^{2t}(dx² + dy²))` with `ξ = ∂_t`, `η = -dt`, and
`φ(dx, dy, dt) = (dx, dy, 0)`. -/
def warped3LCS : LorentzianAlmostParacontactMetricStructure 𝓘(ℝ, E2 × ℝ) Warped3Space where
  toLorentzianParacontact := warped3Pointwise
  metric := warped3Metric
  isLorentzian := by
    have hdim : Module.finrank ℝ (E2 × ℝ) - 1 = 2 := by
      rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
    rw [hdim]; exact isLorentzianMetric_warped3Metric
  contMDiff_ξ := contMDiff_mulInvariantVectorField_infty (TauCeti.SemidirectProdR.reebLie warped3Op)
  contMDiff_φ := by
    refine (TauCeti.Manifold.contMDiff_hom_iff _).2 fun s hs ↦ ?_
    have hξ : ContMDiff 𝓘(ℝ, E2 × ℝ) (𝓘(ℝ, E2 × ℝ).prod 𝓘(ℝ, E2 × ℝ)) ∞
        (T% fun x : Warped3Space ↦ (warped3Pointwise x).ξ) :=
      contMDiff_mulInvariantVectorField_infty (TauCeti.SemidirectProdR.reebLie warped3Op)
    have hη : ContMDiff 𝓘(ℝ, E2 × ℝ) 𝓘(ℝ) ∞
        (fun x ↦ warped3Metric x (warped3Pointwise x).ξ (s x)) := fun x ↦ by
      simpa using (contMDiffAt_totalSpace_iff.mp
        (((warped3Metric.contMDiff.clm_bundle_apply hξ) x).clm_bundle_apply (hs x))).2
    have hcompat : ∀ x : Warped3Space,
        (warped3Pointwise x).IsCompatibleMetric (warped3Metric x).toBilinForm := fun x ↦
      ⟨warped3Metric.symm x, warped3Metric.nondegenerate x, warped3Metric_φ_φ x⟩
    have heq : (fun x ↦ TotalSpace.mk' (E2 × ℝ) x
          ((warped3Pointwise x).φ.toContinuousLinearMap (s x))) =
        fun x ↦ TotalSpace.mk' (E2 × ℝ) x
          ((s + (fun y ↦ warped3Metric y (warped3Pointwise y).ξ (s y)) •
            (fun y ↦ (warped3Pointwise y).ξ)) x) := by
      funext x; congr 1
      change (warped3Pointwise x).φ (s x) =
        s x + warped3Metric x (warped3Pointwise x).ξ (s x) • (warped3Pointwise x).ξ
      rw [warped3Pointwise_φ_eq, ← ContinuousLinearMap.toBilinForm_apply,
        (hcompat x).apply_ξ_left]
    rw [heq]; exact hs.add_section (hη.smul_section hξ)
  metric_φ_φ := warped3Metric_φ_φ

/-- The warped-product structure `warped3LCS` is an `(LCS)_3`-manifold with constant structure
function `α = 1`. -/
theorem isLCSManifold_warped3LCS : warped3LCS.IsLCSManifold (fun _ ↦ 1) := by
  refine warped3LCS.isLCSManifold_of_φ_eq_of_cov_ξ_eq contMDiff_const (fun _ ↦ one_ne_zero) ?_ ?_
  · exact warped3Pointwise_φ_eq
  · intro x u; rw [one_smul]
    obtain ⟨a, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq u
    obtain ⟨v₁, rfl⟩ : ∃ v₁ : E2 × ℝ, TauCeti.SemidirectProdR.ofProd warped3Op v₁ = a :=
      ⟨(TauCeti.SemidirectProdR.ofProd warped3Op).symm a,
        (TauCeti.SemidirectProdR.ofProd warped3Op).apply_symm_apply a⟩
    have hcov := TauCeti.SemidirectProdR.apply_mulInvariantVectorField_eq warped3Op warped3Bilin
      warped3Bilin_isSymm warped3Bilin_nondegenerate (cov := warped3LCS.cov)
      warped3LCS.isLeviCivitaConnection (v₁ := v₁) (v₂ := (0, 1)) (c := (v₁.1, 0))
      (fun d ↦ by
        simp only [warped3Op, neg_apply, ContinuousLinearMap.id_apply, map_zero, smul_zero,
          zero_sub, sub_zero, smul_neg, warped3Bilin_apply, PiLp.neg_apply, PiLp.smul_apply,
          smul_eq_mul, one_mul, PiLp.zero_apply]; ring) x
    change warped3LCS.cov (mulInvariantVectorField (TauCeti.SemidirectProdR.reebLie warped3Op)) x
      (mulInvariantVectorField (TauCeti.SemidirectProdR.ofProd warped3Op v₁) x) = _
    rw [TauCeti.SemidirectProdR.reebLie_def, hcov]
    apply (tangentSpaceCastModel 𝓘(ℝ, E2 × ℝ) x).injective
    rw [TauCeti.SemidirectProdR.tangentSpaceCastModel_mulInvariantVectorField_ofProd]
    change _ = tangentSpaceCastModel 𝓘(ℝ, E2 × ℝ) x
      ((warped3Pointwise x).φ (mulInvariantVectorField
        (TauCeti.SemidirectProdR.ofProd warped3Op v₁) x))
    rw [warped3Pointwise_φ,
      TauCeti.SemidirectProdR.tangentSpaceCastModel_mulInvariantVectorField_ofProd]

/-- `warped3LCS` is **not** LP-cosymplectic (since `∇_u ξ = φ u ≠ 0`). -/
theorem not_isLPCosymplectic_warped3LCS : ¬ warped3LCS.IsLPCosymplectic := fun hcos ↦
  hcos.not_isLCSManifold (by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]; norm_num)
    (fun _ ↦ 1) isLCSManifold_warped3LCS

/-- `warped3LCS` has nonvanishing curvature: `R(X_{e₀}, ξ) ξ = -X_{e₀} ≠ 0` everywhere. -/
theorem warped3LCS_curvature_ne_zero (p : Warped3Space) :
    let X₀ := mulInvariantVectorField
      (TauCeti.SemidirectProdR.horizLie warped3Op (EuclideanSpace.single (0 : Fin 2) 1)) p
    warped3LCS.cov.curvatureTensor p X₀ (warped3LCS.ξ p) (warped3LCS.ξ p) = -X₀ ∧
      warped3LCS.cov.curvatureTensor p X₀ (warped3LCS.ξ p) (warped3LCS.ξ p) ≠ 0 := by
  intro X₀
  have hcurv := isLCSManifold_warped3LCS.curvatureTensor_ξ_right p X₀ (warped3LCS.ξ p)
  have hm : mvfderiv 𝓘(ℝ, E2 × ℝ) (fun _ : Warped3Space ↦ (1 : ℝ)) p = 0 := mvfderiv_const 1
  have hηX : warped3LCS.η p X₀ = 0 := by
    dsimp only [X₀]
    change (warped3Pointwise p).η (mulInvariantVectorField (TauCeti.SemidirectProdR.horizLie
      warped3Op (EuclideanSpace.single (0 : Fin 2) 1)) p) = 0
    rw [warped3Pointwise_η, TauCeti.SemidirectProdR.horizLie_def,
      TauCeti.SemidirectProdR.tangentSpaceCastModel_mulInvariantVectorField_ofProd, neg_zero]
  rw [hm, zero_apply, zero_apply, zero_smul, zero_smul, sub_zero, zero_add,
    warped3LCS.η_ξ, hηX, one_pow, one_smul, zero_smul, sub_zero, neg_one_smul] at hcurv
  refine ⟨hcurv, fun h0 ↦ ?_⟩
  rw [hcurv, neg_eq_zero] at h0
  have h0' := congrArg (fun w ↦ ((tangentSpaceCastModel 𝓘(ℝ, E2 × ℝ) p w).1 : E2) 0) h0
  dsimp only [X₀] at h0'
  rw [TauCeti.SemidirectProdR.horizLie_def,
    TauCeti.SemidirectProdR.tangentSpaceCastModel_mulInvariantVectorField_ofProd,
    expOp_warped3Op_pos] at h0'
  simp only [smul_apply, ContinuousLinearMap.id_apply, PiLp.smul_apply, PiLp.single_apply,
    ite_true, smul_eq_mul, mul_one, map_zero, Prod.fst_zero, PiLp.zero_apply] at h0'
  exact (Real.exp_pos (-p.vert)).ne' h0'

end Warped3Witness

/-! ### 5. Flat `5`-Dimensional LP-Cosymplectic Witness -/

section Minkowski5Witness

local notation "E5" => EuclideanSpace ℝ (Fin 5)

private def minkowski5Sign (i : Fin 5) : ℝ := if i = 0 then -1 else 1

private theorem minkowski5Sign_ne_zero (i : Fin 5) : minkowski5Sign i ≠ 0 := by
  fin_cases i <;> norm_num [minkowski5Sign]

private def minkowski5Bilin : E5 →L[ℝ] E5 →L[ℝ] ℝ :=
  TauCeti.SemidirectProdR.diagSignBilin minkowski5Sign

private theorem minkowski5Bilin_apply (u v : E5) :
    minkowski5Bilin u v = -(u 0 * v 0) + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 + u 4 * v 4 := by
  simp only [minkowski5Bilin, TauCeti.SemidirectProdR.diagSignBilin_apply, Fin.sum_univ_five,
    minkowski5Sign]; norm_num

private theorem minkowski5Bilin_isSymm : minkowski5Bilin.toBilinForm.IsSymm :=
  TauCeti.SemidirectProdR.isSymm_diagSignBilin minkowski5Sign

private theorem minkowski5Bilin_nondegenerate : minkowski5Bilin.toBilinForm.Nondegenerate :=
  TauCeti.SemidirectProdR.nondegenerate_diagSignBilin minkowski5Sign_ne_zero

/-- Smooth flat `5`-dimensional Minkowski metric `-dt² + dx₁² + dx₂² + dx₃² + dx₄²` on
`EuclideanSpace ℝ (Fin 5)`. -/
def minkowski5Metric : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E5)) (M := E5) where
  toContMDiffSection :=
    ⟨fun _ ↦ minkowski5Bilin, by
      refine TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
        (F₁ := E5) (V := TangentSpace 𝓘(ℝ, E5))
        (F₂ := E5 →L[ℝ] ℝ) (W := fun x ↦ TangentSpace 𝓘(ℝ, E5) x →L[ℝ] ℝ)
        (c := fun _ ↦ minkowski5Bilin) fun a x _ hx₂ ↦ ?_
      refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
      simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
        TangentBundle.symmL_model_space]
      let L : TangentSpace 𝓘(ℝ, E5) x →L[ℝ] ℝ := minkowski5Bilin u
      change ((trivializationAt (E5 →L[ℝ] ℝ)
        (fun y ↦ TangentSpace 𝓘(ℝ, E5) y →L[ℝ] ℝ) a).continuousLinearMapAt ℝ x L) v = _
      rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hx₂]
      dsimp only; rw [hom_trivializationAt_apply]
      simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
        TangentBundle.symmL_model_space, Trivial.fiberBundle_trivializationAt',
        Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply]; rfl⟩
  symm _ := minkowski5Bilin_isSymm
  nondegenerate _ := minkowski5Bilin_nondegenerate

@[simp] theorem minkowski5Metric_apply (x : E5) (u v : TangentSpace 𝓘(ℝ, E5) x) :
    minkowski5Metric x u v =
      -(tangentSpaceCastModel 𝓘(ℝ, E5) x u 0 * tangentSpaceCastModel 𝓘(ℝ, E5) x v 0) +
        tangentSpaceCastModel 𝓘(ℝ, E5) x u 1 * tangentSpaceCastModel 𝓘(ℝ, E5) x v 1 +
        tangentSpaceCastModel 𝓘(ℝ, E5) x u 2 * tangentSpaceCastModel 𝓘(ℝ, E5) x v 2 +
        tangentSpaceCastModel 𝓘(ℝ, E5) x u 3 * tangentSpaceCastModel 𝓘(ℝ, E5) x v 3 +
        tangentSpaceCastModel 𝓘(ℝ, E5) x u 4 * tangentSpaceCastModel 𝓘(ℝ, E5) x v 4 :=
  minkowski5Bilin_apply u v

private def minkowski5PhiCLM : E5 →L[ℝ] E5 :=
  (EuclideanSpace.proj (1 : Fin 5)).smulRight (EuclideanSpace.single (1 : Fin 5) 1) -
    (EuclideanSpace.proj (2 : Fin 5)).smulRight (EuclideanSpace.single (2 : Fin 5) 1) +
    (EuclideanSpace.proj (3 : Fin 5)).smulRight (EuclideanSpace.single (3 : Fin 5) 1) -
    (EuclideanSpace.proj (4 : Fin 5)).smulRight (EuclideanSpace.single (4 : Fin 5) 1)

private theorem minkowski5PhiCLM_coord (u : E5) :
    minkowski5PhiCLM u 0 = 0 ∧ minkowski5PhiCLM u 1 = u 1 ∧ minkowski5PhiCLM u 2 = -u 2 ∧
      minkowski5PhiCLM u 3 = u 3 ∧ minkowski5PhiCLM u 4 = -u 4 := by
  simp only [minkowski5PhiCLM, sub_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    EuclideanSpace.coe_proj, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
    smul_eq_mul]; norm_num

private def minkowski5XiVec : E5 := EuclideanSpace.single (0 : Fin 5) 1

private def minkowski5EtaCLM : E5 →L[ℝ] ℝ := -(EuclideanSpace.proj (0 : Fin 5))

private theorem minkowski5EtaCLM_apply (u : E5) : minkowski5EtaCLM u = -u 0 := rfl

private def minkowski5Pointwise (x : E5) :
    ContactGeometry.LorentzianAlmostParacontactStructure (TangentSpace 𝓘(ℝ, E5) x) where
  φ := (tangentSpaceCastModel 𝓘(ℝ, E5) x).symm.toLinearMap ∘ₗ
    minkowski5PhiCLM.toLinearMap ∘ₗ (tangentSpaceCastModel 𝓘(ℝ, E5) x).toLinearMap
  ξ := (tangentSpaceCastModel 𝓘(ℝ, E5) x).symm minkowski5XiVec
  η := minkowski5EtaCLM.toLinearMap ∘ₗ (tangentSpaceCastModel 𝓘(ℝ, E5) x).toLinearMap
  η_ξ := by simp [minkowski5EtaCLM_apply, minkowski5XiVec]
  φ_apply_φ v := by
    apply (tangentSpaceCastModel 𝓘(ℝ, E5) x).injective
    have hφ : ∀ w : TangentSpace 𝓘(ℝ, E5) x,
        tangentSpaceCastModel 𝓘(ℝ, E5) x
          (((tangentSpaceCastModel 𝓘(ℝ, E5) x).symm.toLinearMap ∘ₗ
            minkowski5PhiCLM.toLinearMap ∘ₗ (tangentSpaceCastModel 𝓘(ℝ, E5) x).toLinearMap) w) =
          minkowski5PhiCLM (tangentSpaceCastModel 𝓘(ℝ, E5) x w) :=
      fun w ↦ (tangentSpaceCastModel 𝓘(ℝ, E5) x).apply_symm_apply _
    have hξ : tangentSpaceCastModel 𝓘(ℝ, E5) x
        ((tangentSpaceCastModel 𝓘(ℝ, E5) x).symm minkowski5XiVec) = minkowski5XiVec :=
      (tangentSpaceCastModel 𝓘(ℝ, E5) x).apply_symm_apply _
    rw [hφ, hφ, map_add, map_smul, hξ]
    have hc₁ := minkowski5PhiCLM_coord (tangentSpaceCastModel 𝓘(ℝ, E5) x v)
    have hc₂ := minkowski5PhiCLM_coord (minkowski5PhiCLM (tangentSpaceCastModel 𝓘(ℝ, E5) x v))
    change _ = tangentSpaceCastModel 𝓘(ℝ, E5) x v +
      (-(tangentSpaceCastModel 𝓘(ℝ, E5) x v 0)) • minkowski5XiVec
    ext i
    fin_cases i <;> simp [minkowski5XiVec, hc₁.2.1, hc₁.2.2.1, hc₁.2.2.2.1, hc₁.2.2.2.2,
      hc₂.1, hc₂.2.1, hc₂.2.2.1, hc₂.2.2.2.1, hc₂.2.2.2.2]

@[simp] private theorem minkowski5Pointwise_φ (x : E5) (v : TangentSpace 𝓘(ℝ, E5) x) :
    tangentSpaceCastModel 𝓘(ℝ, E5) x ((minkowski5Pointwise x).φ v) =
      minkowski5PhiCLM (tangentSpaceCastModel 𝓘(ℝ, E5) x v) :=
  (tangentSpaceCastModel 𝓘(ℝ, E5) x).apply_symm_apply _

@[simp] private theorem minkowski5Pointwise_η (x : E5) (v : TangentSpace 𝓘(ℝ, E5) x) :
    (minkowski5Pointwise x).η v = -(tangentSpaceCastModel 𝓘(ℝ, E5) x v 0) := rfl

@[simp] private theorem minkowski5Pointwise_ξ (x : E5) :
    tangentSpaceCastModel 𝓘(ℝ, E5) x (minkowski5Pointwise x).ξ = minkowski5XiVec :=
  (tangentSpaceCastModel 𝓘(ℝ, E5) x).apply_symm_apply _

private theorem minkowski5Metric_φ_φ (x : E5) (u v : TangentSpace 𝓘(ℝ, E5) x) :
    minkowski5Metric x ((minkowski5Pointwise x).φ u) ((minkowski5Pointwise x).φ v) =
      minkowski5Metric x u v + (minkowski5Pointwise x).η u * (minkowski5Pointwise x).η v := by
  have hcu := minkowski5PhiCLM_coord (tangentSpaceCastModel 𝓘(ℝ, E5) x u)
  have hcv := minkowski5PhiCLM_coord (tangentSpaceCastModel 𝓘(ℝ, E5) x v)
  simp only [minkowski5Metric_apply, minkowski5Pointwise_φ, minkowski5Pointwise_η]
  rw [hcu.1, hcu.2.1, hcu.2.2.1, hcu.2.2.2.1, hcu.2.2.2.2,
    hcv.1, hcv.2.1, hcv.2.2.1, hcv.2.2.2.1, hcv.2.2.2.2]; ring

/-- Signature `(4, 1)` of `minkowski5Metric` everywhere on `EuclideanSpace ℝ (Fin 5)`. -/
theorem isLorentzianMetric_minkowski5Metric : IsLorentzianMetric 4 minkowski5Metric := by
  refine isLorentzianMetric_of_signature_eq (x₀ := (0 : E5)) ?_
  let S₀ := minkowski5Pointwise (0 : E5)
  let g₀ := (minkowski5Metric (0 : E5)).toBilinForm
  have hcompat_sig := S₀.isCompatibleMetric_and_signature_of_posDef_ker (g := g₀)
    (minkowski5Metric.symm 0) (fun u v ↦ minkowski5Metric_φ_φ 0 u v) (by
      rintro ⟨u, hu⟩ hu0
      let u' : E5 := tangentSpaceCastModel 𝓘(ℝ, E5) (0 : E5) u
      have hu0' : u' 0 = 0 := by
        have hm := LinearMap.mem_ker.mp hu
        change (minkowski5Pointwise (0 : E5)).η u = 0 at hm
        rw [minkowski5Pointwise_η] at hm; linarith
      change 0 < minkowski5Metric (0 : E5) u u; rw [minkowski5Metric_apply]
      change -(u' 0 * u' 0) + u' 1 * u' 1 + u' 2 * u' 2 + u' 3 * u' 3 + u' 4 * u' 4 > 0
      rw [hu0', mul_zero, neg_zero, zero_add]
      have hpos_coord : u' 1 ≠ 0 ∨ u' 2 ≠ 0 ∨ u' 3 ≠ 0 ∨ u' 4 ≠ 0 := by
        by_contra h; push Not at h; apply hu0; apply Subtype.ext; change u = 0
        apply (tangentSpaceCastModel 𝓘(ℝ, E5) (0 : E5)).injective; rw [map_zero]
        change u' = 0; ext i
        fin_cases i <;> [exact hu0'; exact h.1; exact h.2.1; exact h.2.2.1; exact h.2.2.2]
      rcases hpos_coord with h1 | h2 | h3 | h4
      · nlinarith [mul_self_pos.mpr h1, sq_nonneg (u' 2), sq_nonneg (u' 3), sq_nonneg (u' 4)]
      · nlinarith [mul_self_pos.mpr h2, sq_nonneg (u' 1), sq_nonneg (u' 3), sq_nonneg (u' 4)]
      · nlinarith [mul_self_pos.mpr h3, sq_nonneg (u' 1), sq_nonneg (u' 2), sq_nonneg (u' 4)]
      · nlinarith [mul_self_pos.mpr h4, sq_nonneg (u' 1), sq_nonneg (u' 2), sq_nonneg (u' 3)])
  have hfin : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E5) (0 : E5)) = 5 := finrank_euclideanSpace_fin
  refine Prod.ext ?_ ?_
  · rw [ContMDiffNondegenerateMetric.signature_fst]; change sigPos g₀.toQuadraticMap = 4
    rw [hcompat_sig.2.1, hfin]
  · rw [ContMDiffNondegenerateMetric.signature_snd]; change sigNeg g₀.toQuadraticMap = 1
    exact hcompat_sig.2.2

/-- Smooth flat `5`-dimensional LP-cosymplectic manifold on `EuclideanSpace ℝ (Fin 5)` with
Minkowski metric `-dt² + dx₁² + dx₂² + dx₃² + dx₄²`, `ξ = e₀`, `η = -dt`, and
`φ(t, x₁, x₂, x₃, x₄) = (0, x₁, -x₂, x₃, -x₄)`. -/
def minkowski5LPCosymplectic :
    LorentzianAlmostParacontactMetricStructure 𝓘(ℝ, E5) E5 where
  toLorentzianParacontact := minkowski5Pointwise
  metric := minkowski5Metric
  isLorentzian := by
    have hdim : Module.finrank ℝ E5 - 1 = 4 := by rw [finrank_euclideanSpace_fin]
    rw [hdim]; exact isLorentzianMetric_minkowski5Metric
  contMDiff_ξ := (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
  contMDiff_φ := by
    refine (TauCeti.Manifold.contMDiff_hom_iff _).2 fun s hs ↦ ?_
    have hfs : ContDiff ℝ ∞ (fun y : E5 ↦ tangentSpaceCastModel 𝓘(ℝ, E5) y (s y)) :=
      (contMDiff_vectorSpace_iff_contDiff (n := ∞)).1 hs
    have heq : (fun x : E5 ↦ TotalSpace.mk' E5 x
          ((minkowski5Pointwise x).φ.toContinuousLinearMap (s x))) =
        fun x : E5 ↦ TotalSpace.mk' E5 x
          (minkowski5PhiCLM (tangentSpaceCastModel 𝓘(ℝ, E5) x (s x))) := by
      funext x; congr 1
    rw [heq]
    exact (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 (minkowski5PhiCLM.contDiff.comp hfs)
  metric_φ_φ := minkowski5Metric_φ_φ

private theorem minkowski5_cov_eq_fderiv {Y : Π y : E5, TangentSpace 𝓘(ℝ, E5) y} {x : E5}
    (hY : MDiffAt (T% Y) x) (u : TangentSpace 𝓘(ℝ, E5) x) :
    tangentSpaceCastModel 𝓘(ℝ, E5) x (minkowski5LPCosymplectic.cov Y x u) =
      fderiv ℝ (Y : E5 → E5) x (tangentSpaceCastModel 𝓘(ℝ, E5) x u) := by
  let cov0 := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E5) E5
  have hcompat0 : minkowski5Metric.IsMetricCompatible cov0 := by
    rw [ContMDiffNondegenerateMetric.isMetricCompatible_def]
    intro y Z W hZ hW v
    have hfZ : DifferentiableAt ℝ (Z : E5 → E5) y :=
      TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hZ
    have hfW : DifferentiableAt ℝ (W : E5 → E5) y :=
      TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hW
    let v' : E5 := tangentSpaceCastModel 𝓘(ℝ, E5) y v
    have hd := (minkowski5Bilin.isBoundedBilinearMap.hasFDerivAt (p := (Z y, W y))).comp y
      (hfZ.hasFDerivAt.prodMk hfW.hasFDerivAt)
    have hZ' : tangentSpaceCastModel 𝓘(ℝ, E5) y (cov0 Z y v) = fderiv ℝ (Z : E5 → E5) y v' := by
      simpa only [v', ContinuousLinearEquiv.symm_apply_apply] using
        leviCivitaConnection_eq_fderiv_model_space (x := y) hfZ v'
    have hW' : tangentSpaceCastModel 𝓘(ℝ, E5) y (cov0 W y v) = fderiv ℝ (W : E5 → E5) y v' := by
      simpa only [v', ContinuousLinearEquiv.symm_apply_apply] using
        leviCivitaConnection_eq_fderiv_model_space (x := y) hfW v'
    have hfun : (fun z ↦ minkowski5Metric z (Z z) (W z)) =
        (fun p : E5 × E5 ↦ minkowski5Bilin p.1 p.2) ∘ fun z ↦ (Z z, W z) := rfl
    rw [mvfderiv_eq_fderiv, hfun, hd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      IsBoundedBilinearMap.deriv_apply]
    change minkowski5Bilin (tangentSpaceCastModel 𝓘(ℝ, E5) y (Z y)) (fderiv ℝ (W : E5 → E5) y v') +
        minkowski5Bilin (fderiv ℝ (Z : E5 → E5) y v') (tangentSpaceCastModel 𝓘(ℝ, E5) y (W y)) =
      minkowski5Bilin (tangentSpaceCastModel 𝓘(ℝ, E5) y (cov0 Z y v))
        (tangentSpaceCastModel 𝓘(ℝ, E5) y (W y)) +
      minkowski5Bilin (tangentSpaceCastModel 𝓘(ℝ, E5) y (Z y))
        (tangentSpaceCastModel 𝓘(ℝ, E5) y (cov0 W y v))
    rw [hZ', hW', add_comm]
  have hLC0 : minkowski5Metric.IsLeviCivitaConnection cov0 :=
    ⟨hcompat0, CovariantDerivative.torsion_leviCivitaConnection_eq_zero 𝓘(ℝ, E5)⟩
  have huniq := minkowski5LPCosymplectic.isLeviCivitaConnection.uniqueness hLC0 hY u
  have hfY : DifferentiableAt ℝ (Y : E5 → E5) x :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hY
  have hY' :=
    leviCivitaConnection_eq_fderiv_model_space (x := x) hfY (tangentSpaceCastModel 𝓘(ℝ, E5) x u)
  exact (congrArg (tangentSpaceCastModel 𝓘(ℝ, E5) x) huniq).trans
    (by simpa only [ContinuousLinearEquiv.symm_apply_apply] using hY')

/-- `minkowski5LPCosymplectic` is **LP-cosymplectic** (`∇ φ = 0` and `∇ ξ = 0`). -/
theorem isLPCosymplectic_minkowski5 : minkowski5LPCosymplectic.IsLPCosymplectic := by
  refine ⟨fun Y x u hY ↦ ?_, fun x u ↦ ?_⟩
  · have hfY : DifferentiableAt ℝ (Y : E5 → E5) x :=
      TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hY
    have hφY : MDiffAt (T% fun y ↦ minkowski5LPCosymplectic.φ y (Y y)) x :=
      minkowski5LPCosymplectic.mdifferentiableAt_φ_apply hY
    apply (tangentSpaceCastModel 𝓘(ℝ, E5) x).injective
    rw [LorentzianAlmostParacontactMetricStructure.covDerivPhi_def, map_sub, map_zero,
      minkowski5_cov_eq_fderiv hφY u]
    have hφ_cast : tangentSpaceCastModel 𝓘(ℝ, E5) x
        (minkowski5LPCosymplectic.φ x (minkowski5LPCosymplectic.cov Y x u)) =
        minkowski5PhiCLM (tangentSpaceCastModel 𝓘(ℝ, E5) x
          (minkowski5LPCosymplectic.cov Y x u)) := minkowski5Pointwise_φ x _
    rw [hφ_cast, minkowski5_cov_eq_fderiv hY u]
    have hcomp : (fun y ↦ minkowski5LPCosymplectic.φ y (Y y)) =
        minkowski5PhiCLM ∘ (Y : E5 → E5) := funext fun y ↦ by
      apply (tangentSpaceCastModel 𝓘(ℝ, E5) y).injective
      change tangentSpaceCastModel 𝓘(ℝ, E5) y ((minkowski5Pointwise y).φ (Y y)) = _
      rw [minkowski5Pointwise_φ]; rfl
    rw [hcomp, (minkowski5PhiCLM.hasFDerivAt.comp x hfY.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, sub_self]
  · apply (tangentSpaceCastModel 𝓘(ℝ, E5) x).injective
    rw [map_zero, minkowski5_cov_eq_fderiv (minkowski5LPCosymplectic.mdifferentiableAt_ξ x) u]
    have hconst : (minkowski5LPCosymplectic.ξ : E5 → E5) = fun _ ↦ minkowski5XiVec :=
      funext fun y ↦ by
        apply (tangentSpaceCastModel 𝓘(ℝ, E5) y).injective
        change tangentSpaceCastModel 𝓘(ℝ, E5) y (minkowski5Pointwise y).ξ = _
        rw [minkowski5Pointwise_ξ]; rfl
    simp only [hconst, fderiv_const_apply, zero_apply]

/-- `minkowski5LPCosymplectic` is **not** an `(LCS)_5`-manifold for any `α`. -/
theorem not_isLCSManifold_minkowski5 (α : E5 → ℝ) :
    ¬ minkowski5LPCosymplectic.IsLCSManifold α :=
  isLPCosymplectic_minkowski5.not_isLCSManifold
    (by rw [finrank_euclideanSpace_fin]; norm_num) α

end Minkowski5Witness

end ContactGeometry

end
