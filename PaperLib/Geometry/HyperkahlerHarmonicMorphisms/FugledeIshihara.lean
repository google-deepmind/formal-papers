/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HyperkahlerHarmonicMorphisms.HorizontalConformality
public import PaperLib.Geometry.HyperkahlerHarmonicMorphisms.Kahler
public import PaperLib.Geometry.HyperkahlerHarmonicMorphisms.TensionField

import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace

/-!
# The Fuglede–Ishihara Theorem and Lichnerowicz's Kähler Harmonicity Theorem

Characterization of harmonic morphisms between Riemannian manifolds as horizontally weakly conformal
harmonic maps (Fuglede 1978, Ishihara 1979), polynomial harmonic two-jets on flat inner product
spaces, Lichnerowicz's Kähler harmonicity theorem for pseudoholomorphic maps between Kähler
manifolds, and automatic Kähler parallelism and harmonic-morphism structure for pseudoholomorphic
maps into two-dimensional Riemannian-Hermitian surfaces.

## Main declarations

* `TauCeti.IsHorizontallyWeaklyConformalAtWith.laplaceBeltrami_comp`,
  `TauCeti.IsHorizontallyWeaklyConformalWith.laplaceBeltrami_comp_of_isHarmonicMap`, and
  `TauCeti.IsHorizontallyWeaklyConformal.isHarmonicMorphism_of_isHarmonicMap`: Laplacian
  intertwining and sufficiency of horizontally weakly conformal harmonic maps.
* `TauCeti.Manifold.AdmitsLocalHarmonicTwoJetsAt`, `TauCeti.Manifold.AdmitsLocalHarmonicTwoJets`,
  `TauCeti.Manifold.admitsLocalHarmonicTwoJets_modelSpace`,
  `TauCeti.Manifold.isHarmonicMorphism_iff_isHarmonicMap_and_isHorizontallyWeaklyConformal`, and
  `TauCeti.Manifold.isHarmonicMorphism_vectorSpace_orthonormalBasis_iff`: local harmonic two-jets,
  global flat-space polynomials, and the **Fuglede–Ishihara Theorem**.
* `TauCeti.IsPseudoholomorphic.mapSecondFundamentalForm_apply_right`,
  `TauCeti.IsPseudoholomorphic.mapSecondFundamentalForm_apply_apply_eq_neg`, and
  `TauCeti.IsPseudoholomorphic.isHarmonicMap`: **Lichnerowicz's Kähler harmonicity theorem**.
* `TauCeti.SmoothAlmostComplexStructure.IsRiemannianHermitian.isKahlerStructure_of_finrank_eq_two`,
  `TauCeti.IsPseudoholomorphic.isHorizontallyWeaklyConformal_of_finrank_eq_two`, and
  `TauCeti.IsPseudoholomorphic.isHarmonicMorphism_of_finrank_eq_two`: two-dimensional Kähler
  parallelism, Riemann-surface harmonic morphisms, and `[Nontrivial]` witnesses.
-/

public section
noncomputable section

open Bundle FiberBundle CovariantDerivative Filter Function Set
open scoped ContDiff Gradient InnerProductSpace Laplacian Manifold RealInnerProductSpace
  TauCeti Topology
namespace TauCeti

/-! ### 1. Fuglede–Ishihara sufficiency and Laplace–Beltrami intertwining -/

section Sufficiency
variable {E H M F G N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} [J.Boundaryless] [TopologicalSpace N] [ChartedSpace G N]
  [IsManifold J 2 N] [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
/-- **Horizontally weakly conformal Laplace–Beltrami chain rule.** If `φ : M → N` is `C²` at `x`
and horizontally weakly conformal at `x` with dilation `c`, then for every `u : N → ℝ` that is `C²`
at `φ x`, `Δ_M(u ∘ φ)(x) = ⟪∇^N u(φ x), τ(φ)(x)⟫ + c ^ 2 * Δ_N u(φ x)`. -/
theorem IsHorizontallyWeaklyConformalAtWith.laplaceBeltrami_comp {φ : M → N} {c : ℝ} {x : M}
    (hconf : IsHorizontallyWeaklyConformalAtWith I J φ c x) (hφ : ContMDiffAt I J 2 φ x)
    {u : N → ℝ} (hu : ContMDiffAt J 𝓘(ℝ) 2 u (φ x)) :
    Manifold.laplaceBeltrami I (u ∘ φ) x =
      ⟪Manifold.mgradient J u (φ x), Manifold.tensionField I J φ x⟫_ℝ +
        c ^ 2 * Manifold.laplaceBeltrami J u (φ x) := by
  let _ := VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  let _ := VectorBundle.finiteDimensional ℝ F (TangentSpace J) (φ x)
  let bE := stdOrthonormalBasis ℝ (TangentSpace I x)
  let bF := stdOrthonormalBasis ℝ (TangentSpace J (φ x))
  let B : TangentSpace J (φ x) →ₗ[ℝ] TangentSpace J (φ x) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (Manifold.hessian J u (φ x))
      (fun v₁ v₂ w ↦ Manifold.hessian_add_left J u (φ x) v₁ v₂ w)
      (fun r v w ↦ Manifold.hessian_smul_left J u (φ x) r v w)
      (fun v w₁ w₂ ↦ Manifold.hessian_add_right J u (φ x) v w₁ w₂)
      (fun r v w ↦ Manifold.hessian_smul_right J u (φ x) r v w)
  rw [Manifold.laplaceBeltrami_comp_manifold hφ hu bE]
  have hsum := hconf.isHorizontallyWeaklyConformalWith_mfderiv.sum_bilinear_map_apply bE bF B
  simp only [B, LinearMap.mk₂_apply, smul_eq_mul,
    ← Manifold.laplaceBeltrami_eq_sum_hessian J u (φ x) bF] at hsum
  rw [hsum]

/-- **Pointwise Laplace–Beltrami intertwining** at a point where `φ` is harmonic and horizontally
weakly conformal with dilation `c`: `Δ_M(u ∘ φ)(x) = c ^ 2 * Δ_N u(φ x)`. -/
theorem IsHorizontallyWeaklyConformalAtWith.laplaceBeltrami_comp_of_isHarmonicMapAt
    {φ : M → N} {c : ℝ} {x : M} (hconf : IsHorizontallyWeaklyConformalAtWith I J φ c x)
    (hharm : Manifold.IsHarmonicMapAt I J φ x) {u : N → ℝ} (hu : ContMDiffAt J 𝓘(ℝ) 2 u (φ x)) :
    Manifold.laplaceBeltrami I (u ∘ φ) x = c ^ 2 * Manifold.laplaceBeltrami J u (φ x) := by
  rcases Manifold.isHarmonicMapAt_iff.mp hharm with ⟨hφ, hτ⟩
  rw [hconf.laplaceBeltrami_comp hφ hu, hτ, inner_zero_right, zero_add]

/-- **Global Laplace–Beltrami intertwining** for a harmonic map `φ : M → N` that is horizontally
weakly conformal with dilation `lam : M → ℝ`: `Δ_M(u ∘ φ)(x) = lam x ^ 2 * Δ_N u(φ x)`. -/
theorem IsHorizontallyWeaklyConformalWith.laplaceBeltrami_comp_of_isHarmonicMap
    {φ : M → N} {lam : M → ℝ} (hconf : IsHorizontallyWeaklyConformalWith I J φ lam)
    (hharm : Manifold.IsHarmonicMap I J φ) {x : M}
    {u : N → ℝ} (hu : ContMDiffAt J 𝓘(ℝ) 2 u (φ x)) :
    Manifold.laplaceBeltrami I (u ∘ φ) x = lam x ^ 2 * Manifold.laplaceBeltrami J u (φ x) :=
  (isHorizontallyWeaklyConformalWith_iff.mp hconf x).laplaceBeltrami_comp_of_isHarmonicMapAt
    (hharm.isHarmonicMapAt x) hu

/-- **Fuglede–Ishihara sufficiency (explicit dilation):** every `C²` harmonic map that is
horizontally weakly conformal with dilation `lam` is a harmonic morphism. -/
theorem IsHorizontallyWeaklyConformalWith.isHarmonicMorphism_of_isHarmonicMap
    {φ : M → N} {lam : M → ℝ} (hconf : IsHorizontallyWeaklyConformalWith I J φ lam)
    (hharm : Manifold.IsHarmonicMap I J φ) : Manifold.IsHarmonicMorphism I J φ := by
  have hφ : ContMDiff I J 2 φ := (Manifold.isHarmonicMap_iff.mp hharm).1
  refine Manifold.isHarmonicMorphism_iff.mpr ⟨hφ.continuous, fun V hVopen u hu hΔ ↦ ?_⟩
  refine ⟨hu.comp hφ.contMDiffOn (fun _ hx ↦ hx), fun x hx ↦ ?_⟩
  rw [hconf.laplaceBeltrami_comp_of_isHarmonicMap hharm (hu.contMDiffAt (hVopen.mem_nhds hx)),
    hΔ (φ x) hx, mul_zero]

/-- **Fuglede–Ishihara sufficiency:** every horizontally weakly conformal harmonic map into a
boundaryless Riemannian manifold is a harmonic morphism. -/
theorem IsHorizontallyWeaklyConformal.isHarmonicMorphism_of_isHarmonicMap {φ : M → N}
    (hconf : IsHorizontallyWeaklyConformal I J φ) (hharm : Manifold.IsHarmonicMap I J φ) :
    Manifold.IsHarmonicMorphism I J φ := by
  obtain ⟨lam, hlam⟩ := isHorizontallyWeaklyConformal_iff.mp hconf
  exact hlam.isHarmonicMorphism_of_isHarmonicMap hharm
end Sufficiency

/-! ### 2. Local harmonic two-jets, Euclidean polynomials, and Fuglede–Ishihara equivalence -/

namespace Manifold

section LocalHarmonicTwoJets
variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G]
/-- A Riemannian manifold `N` **admits local harmonic two-jets at** `y : N` if every covector
`α : T_y N →L[ℝ] ℝ` and every symmetric trace-free continuous bilinear form
`B : T_y N →L[ℝ] T_y N →L[ℝ] ℝ` occur as `mvfderiv J u y` and `hessian J u y` of a `C²` function
`u : N → ℝ` that is harmonic (`laplaceBeltrami J u = 0`) on an open neighborhood of `y`. -/
def AdmitsLocalHarmonicTwoJetsAt (J : ModelWithCorners ℝ F G) {N : Type*}
    [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 2 N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)] (y : N) : Prop :=
  ∀ (α : TangentSpace J y →L[ℝ] ℝ) (B : TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ),
    (∀ v w, B v w = B w v) →
    ∑ j, B (stdOrthonormalBasis ℝ (TangentSpace J y) j)
        (stdOrthonormalBasis ℝ (TangentSpace J y) j) = 0 →
    ∃ (V : Set N) (u : N → ℝ), IsOpen V ∧ y ∈ V ∧ ContMDiffOn J 𝓘(ℝ) 2 u V ∧
      (∀ z ∈ V, laplaceBeltrami J u z = 0) ∧
      mvfderiv J u y = α ∧ ∀ v w, hessian J u y v w = B v w

/-- Definitional unfolding of `TauCeti.Manifold.AdmitsLocalHarmonicTwoJetsAt`. -/
theorem admitsLocalHarmonicTwoJetsAt_def (J : ModelWithCorners ℝ F G) {N : Type*}
    [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 2 N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)] (y : N) :
    AdmitsLocalHarmonicTwoJetsAt J y =
      ∀ (α : TangentSpace J y →L[ℝ] ℝ) (B : TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ),
        (∀ v w, B v w = B w v) →
        ∑ j, B (stdOrthonormalBasis ℝ (TangentSpace J y) j)
            (stdOrthonormalBasis ℝ (TangentSpace J y) j) = 0 →
        ∃ (V : Set N) (u : N → ℝ), IsOpen V ∧ y ∈ V ∧ ContMDiffOn J 𝓘(ℝ) 2 u V ∧
          (∀ z ∈ V, laplaceBeltrami J u z = 0) ∧
          mvfderiv J u y = α ∧ ∀ v w, hessian J u y v w = B v w := by
  rw [AdmitsLocalHarmonicTwoJetsAt]

@[grind =] theorem admitsLocalHarmonicTwoJetsAt_iff {J : ModelWithCorners ℝ F G} {N : Type*}
    [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 2 N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)] {y : N} :
    AdmitsLocalHarmonicTwoJetsAt J y ↔
      ∀ (α : TangentSpace J y →L[ℝ] ℝ) (B : TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ),
        (∀ v w, B v w = B w v) →
        ∑ j, B (stdOrthonormalBasis ℝ (TangentSpace J y) j)
            (stdOrthonormalBasis ℝ (TangentSpace J y) j) = 0 →
        ∃ (V : Set N) (u : N → ℝ), IsOpen V ∧ y ∈ V ∧ ContMDiffOn J 𝓘(ℝ) 2 u V ∧
          (∀ z ∈ V, laplaceBeltrami J u z = 0) ∧
          mvfderiv J u y = α ∧ ∀ v w, hessian J u y v w = B v w := by
  rw [AdmitsLocalHarmonicTwoJetsAt]

/-- A Riemannian manifold `N` **admits local harmonic two-jets** if it admits local harmonic
two-jets at every point `y : N`. -/
def AdmitsLocalHarmonicTwoJets (J : ModelWithCorners ℝ F G) (N : Type*)
    [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 2 N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)] : Prop :=
  ∀ y : N, AdmitsLocalHarmonicTwoJetsAt J y

/-- Definitional unfolding of `TauCeti.Manifold.AdmitsLocalHarmonicTwoJets`. -/
theorem admitsLocalHarmonicTwoJets_def (J : ModelWithCorners ℝ F G) (N : Type*)
    [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 2 N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)] :
    AdmitsLocalHarmonicTwoJets J N = ∀ y : N, AdmitsLocalHarmonicTwoJetsAt J y := by
  rw [AdmitsLocalHarmonicTwoJets]

@[grind =] theorem admitsLocalHarmonicTwoJets_iff {J : ModelWithCorners ℝ F G} {N : Type*}
    [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 2 N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)] :
    AdmitsLocalHarmonicTwoJets J N ↔ ∀ y : N, AdmitsLocalHarmonicTwoJetsAt J y := by
  rw [AdmitsLocalHarmonicTwoJets]

/-- Orthonormal-basis-independent instantiation of `AdmitsLocalHarmonicTwoJetsAt`: if `B` has zero
trace in any orthonormal basis `b` of `TangentSpace J y`, a local harmonic realization exists. -/
theorem AdmitsLocalHarmonicTwoJetsAt.exists_of_orthonormalBasis
    {J : ModelWithCorners ℝ F G} {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
    [IsManifold J 2 N] [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)] {y : N}
    (h : AdmitsLocalHarmonicTwoJetsAt J y) {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (TangentSpace J y)) (α : TangentSpace J y →L[ℝ] ℝ)
    (B : TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ)
    (hBsymm : ∀ v w, B v w = B w v) (hBtr : ∑ j : κ, B (b j) (b j) = 0) :
    ∃ (V : Set N) (u : N → ℝ), IsOpen V ∧ y ∈ V ∧ ContMDiffOn J 𝓘(ℝ) 2 u V ∧
      (∀ z ∈ V, laplaceBeltrami J u z = 0) ∧
      mvfderiv J u y = α ∧ ∀ v w, hessian J u y v w = B v w := by
  let _ := VectorBundle.finiteDimensional ℝ F (TangentSpace J) y
  have hstd : ∑ j, B (stdOrthonormalBasis ℝ (TangentSpace J y) j)
      (stdOrthonormalBasis ℝ (TangentSpace J y) j) = 0 := by
    have h1 := LinearMap.BilinMap.metricTrace_eq_sum B.toLinearMap₁₂
      (stdOrthonormalBasis ℝ (TangentSpace J y))
    have h2 := LinearMap.BilinMap.metricTrace_eq_sum B.toLinearMap₁₂ b
    simp only [ContinuousLinearMap.toLinearMap₁₂_apply] at h1 h2
    exact h1.symm.trans (h2.trans hBtr)
  exact (admitsLocalHarmonicTwoJetsAt_iff.mp h) α B hBsymm hstd
end LocalHarmonicTwoJets

section ModelSpaceTwoJets
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
/-- Every finite-dimensional real inner product space `F` admits global polynomial harmonic
two-jets at every point `y : F`, given by `z ↦ α'(z - y) + (1 / 2) * B'(z - y)(z - y)`. -/
theorem admitsLocalHarmonicTwoJetsAt_modelSpace (y : F) :
    AdmitsLocalHarmonicTwoJetsAt 𝓘(ℝ, F) y := by
  rw [admitsLocalHarmonicTwoJetsAt_iff]
  intro α B hBsymm hBtr
  let e : TangentSpace 𝓘(ℝ, F) y ≃ₗᵢ[ℝ] F :=
    (NormedSpace.fromTangentSpace y).toLinearEquiv.isometryOfInner inner_tangentSpace_vectorSpace
  let esym : F →L[ℝ] TangentSpace 𝓘(ℝ, F) y :=
    (NormedSpace.fromTangentSpace y).symm.toContinuousLinearMap
  let α' : F →L[ℝ] ℝ := α.comp esym
  let B' : F →L[ℝ] F →L[ℝ] ℝ := ((B.comp esym).flip.comp esym).flip
  have hB'_apply (a b : F) : B' a b = B (esym a) (esym b) := rfl
  have hB'symm (a b : F) : B' a b = B' b a := hBsymm (esym a) (esym b)
  let u : F → ℝ := fun z ↦ α' (z - y) + (1 / 2 : ℝ) * B' (z - y) (z - y)
  have hsub : ContDiff ℝ ∞ (fun z : F ↦ z - y) := contDiff_id.sub contDiff_const
  have hu_smooth : ContDiff ℝ ∞ u := (α'.contDiff.comp hsub).add
    (contDiff_const.mul (B'.isBoundedBilinearMap.contDiff.comp (hsub.prodMk hsub)))
  have hfderiv (z : F) : HasFDerivAt u (α' + B' (z - y)) z := by
    have hsub_d : HasFDerivAt (fun w : F ↦ w - y) (ContinuousLinearMap.id ℝ F) z :=
      (hasFDerivAt_id z).sub_const y
    have h1 : HasFDerivAt (fun w : F ↦ α' (w - y)) α' z :=
      (α'.hasFDerivAt.comp z hsub_d).congr_fderiv (ContinuousLinearMap.comp_id α')
    have h2 : HasFDerivAt (fun w : F ↦ B' (w - y) (w - y)) (B' (z - y) + B'.flip (z - y)) z := by
      have hp := (B'.isBoundedBilinearMap.hasFDerivAt (z - y, z - y)).comp z
        (hsub_d.prodMk hsub_d)
      exact hp.congr_fderiv (ContinuousLinearMap.ext fun w ↦ by simp)
    refine (h1.add (h2.const_mul (1 / 2 : ℝ))).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    simp only [add_apply, smul_apply, ContinuousLinearMap.flip_apply, smul_eq_mul, hB'symm w]
    ring
  have hfderiv2 (z : F) : fderiv ℝ (fderiv ℝ u) z = B' := by
    rw [show fderiv ℝ u = fun w ↦ α' + B' (w - y) from funext fun w ↦ (hfderiv w).fderiv]
    exact (((hasFDerivAt_const α' z).add
      (B'.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const y))).congr_fderiv
        (by rw [zero_add, ContinuousLinearMap.comp_id])).fderiv
  have hHess (z : F) (v w : TangentSpace 𝓘(ℝ, F) z) :
      hessian 𝓘(ℝ, F) u z v w =
        B' (NormedSpace.fromTangentSpace z v) (NormedSpace.fromTangentSpace z w) := by
    have hgrad_eq : ∇ u = fun w ↦ (InnerProductSpace.toDual ℝ F).symm (α' + B' (w - y)) :=
      funext fun w ↦ ((hasGradientAt_iff_hasFDerivAt (𝕜 := ℝ)).mpr
        (by simpa using hfderiv w)).gradient
    have hgrad : DifferentiableAt ℝ (∇ u) z := by
      rw [hgrad_eq]
      exact (InnerProductSpace.toDual ℝ F).symm.differentiableAt.comp z
        ((differentiableAt_const α').add
          (B'.differentiableAt.comp z (differentiableAt_id.sub_const y)))
    rw [hessian_eq_iteratedFDeriv_model_space hgrad, iteratedFDeriv_two_apply, hfderiv2 z]
    rfl
  refine ⟨Set.univ, u, isOpen_univ, mem_univ y,
    (hu_smooth.of_le (by simp)).contMDiff.contMDiffOn, fun z _ ↦ ?_, ?_, fun v w ↦ ?_⟩
  · let b0 := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, F) y)
    let ez : TangentSpace 𝓘(ℝ, F) z ≃ₗᵢ[ℝ] F :=
      (NormedSpace.fromTangentSpace z).toLinearEquiv.isometryOfInner inner_tangentSpace_vectorSpace
    let bz := (b0.map e).map ez.symm
    rw [laplaceBeltrami_eq_sum_hessian 𝓘(ℝ, F) u z bz]
    have hsum : ∑ i, hessian 𝓘(ℝ, F) u z (bz i) (bz i) = ∑ i, B (b0 i) (b0 i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hHess]
      have hz_eq :
          NormedSpace.fromTangentSpace z (bz i) = NormedSpace.fromTangentSpace y (b0 i) := by
        change (NormedSpace.fromTangentSpace z)
          (ez.toLinearEquiv.symm (e.toLinearEquiv (b0 i))) = _
        have hez : ez.toLinearEquiv = (NormedSpace.fromTangentSpace z).toLinearEquiv :=
          LinearEquiv.isometryOfInner_toLinearEquiv _ _
        have hey : e.toLinearEquiv = (NormedSpace.fromTangentSpace y).toLinearEquiv :=
          LinearEquiv.isometryOfInner_toLinearEquiv _ _
        rw [hez, hey]
        exact (NormedSpace.fromTangentSpace z).apply_symm_apply _
      rw [hz_eq, hB'_apply]; simp [esym]
    rw [hsum, hBtr]
  · ext v
    rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, (hfderiv y).fderiv, sub_self,
      map_zero, add_zero]
    simp [α', esym]
  · rw [hHess, hB'_apply]; simp [esym]

/-- Every finite-dimensional real inner product space `F` satisfies
`AdmitsLocalHarmonicTwoJets 𝓘(ℝ, F) F`. -/
theorem admitsLocalHarmonicTwoJets_modelSpace : AdmitsLocalHarmonicTwoJets 𝓘(ℝ, F) F :=
  admitsLocalHarmonicTwoJets_iff.mpr admitsLocalHarmonicTwoJetsAt_modelSpace
end ModelSpaceTwoJets

section FugledeIshiharaEquivalence
variable {E H M F G N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} [J.Boundaryless] [TopologicalSpace N] [ChartedSpace G N]
  [IsManifold J 2 N] [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
/-- **Fuglede–Ishihara necessity.** If `(N, h)` admits local harmonic two-jets at every point,
then every `C²` harmonic morphism `φ : M → N` is both a harmonic map (`τ(φ) = 0`) and
horizontally weakly conformal. -/
theorem IsHarmonicMorphism.isHarmonicMap_and_isHorizontallyWeaklyConformal
    (hjets : AdmitsLocalHarmonicTwoJets J N) {φ : M → N} (hφ : ContMDiff I J 2 φ)
    (hmorph : IsHarmonicMorphism I J φ) :
    IsHarmonicMap I J φ ∧ TauCeti.IsHorizontallyWeaklyConformal I J φ := by
  have hpull := (isHarmonicMorphism_iff.mp hmorph).2
  have hτ : ∀ x : M, tensionField I J φ x = 0 := fun x ↦ by
    let _ := VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
    let _ := VectorBundle.finiteDimensional ℝ F (TangentSpace J) (φ x)
    refine ext_inner_left ℝ fun w ↦ ?_
    obtain ⟨V, u, hVopen, hyV, hu, hΔu, hdu, hHu⟩ :=
      (admitsLocalHarmonicTwoJetsAt_iff.mp (admitsLocalHarmonicTwoJets_iff.mp hjets (φ x)))
        (innerSL ℝ w) 0 (fun _ _ ↦ rfl) (by simp)
    have hΔcomp := (hpull V hVopen u hu hΔu).2 x hyV
    have hchain := mvfderiv_tensionField (hφ x) (hu.contMDiffAt (hVopen.mem_nhds hyV))
      (stdOrthonormalBasis ℝ (TangentSpace I x))
    have hH0 : ∑ i, hessian J u (φ x)
        (mfderiv I J φ x (stdOrthonormalBasis ℝ (TangentSpace I x) i))
        (mfderiv I J φ x (stdOrthonormalBasis ℝ (TangentSpace I x) i)) = 0 := by simp [hHu]
    rw [hdu, innerSL_apply_apply, hΔcomp, hH0, sub_zero] at hchain
    rwa [inner_zero_right]
  have hharm : IsHarmonicMap I J φ := isHarmonicMap_iff.mpr ⟨hφ, hτ⟩
  refine ⟨hharm, TauCeti.isHorizontallyWeaklyConformal_iff_mfderiv_horizontalDilation.mpr
    (TauCeti.isHorizontallyWeaklyConformalWith_iff.mpr fun x ↦ ?_)⟩
  let _ := VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  let _ := VectorBundle.finiteDimensional ℝ F (TangentSpace J) (φ x)
  refine TauCeti.isHorizontallyWeaklyConformalAtWith_iff.mpr
    ⟨(hφ x).mdifferentiableAt (by norm_num), ?_⟩
  rw [← ContinuousLinearMap.isHorizontallyWeaklyConformal_iff_horizontalDilation]
  set L := mfderiv I J φ x
  let bE := stdOrthonormalBasis ℝ (TangentSpace I x)
  let bF := stdOrthonormalBasis ℝ (TangentSpace J (φ x))
  have hB_vanish (B : TangentSpace J (φ x) →L[ℝ] TangentSpace J (φ x) →L[ℝ] ℝ)
      (hBsymm : ∀ v w, B v w = B w v) (hBtr : ∑ j, B (bF j) (bF j) = 0) :
      ∑ i, B (L (bE i)) (L (bE i)) = 0 := by
    obtain ⟨V, u, hVopen, hyV, hu, hΔu, -, hHu⟩ :=
      (admitsLocalHarmonicTwoJets_iff.mp hjets (φ x)).exists_of_orthonormalBasis bF 0 B hBsymm hBtr
    have hchain := laplaceBeltrami_comp_manifold (hφ x) (hu.contMDiffAt (hVopen.mem_nhds hyV)) bE
    rw [(hpull V hVopen u hu hΔu).2 x hyV, hτ x, inner_zero_right, zero_add] at hchain
    simpa only [L, hHu] using hchain.symm
  have hparseval (a b : TangentSpace J (φ x)) :
      ∑ i, ⟪a, L (bE i)⟫_ℝ * ⟪b, L (bE i)⟫_ℝ =
        ⟪ContinuousLinearMap.adjoint L a, ContinuousLinearMap.adjoint L b⟫_ℝ := by
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans
      (bE.sum_inner_mul_inner (ContinuousLinearMap.adjoint L a) (ContinuousLinearMap.adjoint L b))
    congr 1
    · rw [← ContinuousLinearMap.adjoint_inner_left L (bE i) a]
    · rw [← ContinuousLinearMap.adjoint_inner_left L (bE i) b, real_inner_comm]
  set n := Module.finrank ℝ F
  have hn_eq : Module.finrank ℝ (TangentSpace J (φ x)) = n := TauCeti.finrank_tangentSpace (φ x)
  rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
  · have hsub : Subsingleton (TangentSpace J (φ x)) := Module.finrank_zero_iff.mp (hn_eq.trans hn0)
    exact ContinuousLinearMap.isHorizontallyWeaklyConformal_iff.mpr
      ⟨0, (ContinuousLinearMap.isHorizontallyWeaklyConformalWith_iff_inner_adjoint le_rfl).mpr
        fun w₁ w₂ ↦ by
          rw [Subsingleton.elim w₁ 0, map_zero, inner_zero_left, sq, zero_mul, zero_mul]⟩
  · let j₀ : Fin (Module.finrank ℝ (TangentSpace J (φ x))) := ⟨0, hn_eq ▸ hn_pos⟩
    let lam : ℝ := ‖ContinuousLinearMap.adjoint L (bF j₀)‖
    refine ContinuousLinearMap.isHorizontallyWeaklyConformal_iff.mpr
      ⟨lam, (ContinuousLinearMap.isHorizontallyWeaklyConformalWith_iff_orthonormalBasis_adjoint
        bF (norm_nonneg _)).mpr ⟨fun j ↦ ?_, fun j k hjk ↦ ?_⟩⟩
    · by_cases hjj₀ : j = j₀
      · subst hjj₀; rfl
      · let B : TangentSpace J (φ x) →L[ℝ] TangentSpace J (φ x) →L[ℝ] ℝ :=
          (innerSL ℝ (bF j)).smulRight (innerSL ℝ (bF j)) -
            (innerSL ℝ (bF j₀)).smulRight (innerSL ℝ (bF j₀))
        have hB_app (v w : TangentSpace J (φ x)) :
            B v w = ⟪bF j, v⟫_ℝ * ⟪bF j, w⟫_ℝ - ⟪bF j₀, v⟫_ℝ * ⟪bF j₀, w⟫_ℝ := by simp [B]
        have hBtr : ∑ l, B (bF l) (bF l) = 0 := by
          simp only [hB_app, Finset.sum_sub_distrib]
          have h1 : ∀ a, ∑ l, ⟪bF a, bF l⟫_ℝ * ⟪bF a, bF l⟫_ℝ = 1 := fun a ↦ by
            rw [Finset.sum_eq_single a (fun l _ hla ↦ by rw [bF.orthonormal.2 hla.symm, zero_mul])
              (fun ha ↦ absurd (Finset.mem_univ a) ha),
              real_inner_self_eq_norm_sq, bF.orthonormal.1 a, one_pow, mul_one]
          rw [h1 j, h1 j₀, sub_self]
        have hv := hB_vanish B (fun v w ↦ by simp only [hB_app]; ring) hBtr
        simp only [hB_app, Finset.sum_sub_distrib] at hv
        rw [hparseval, hparseval, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hv
        have hsq : ‖ContinuousLinearMap.adjoint L (bF j)‖ ^ 2 = lam ^ 2 := sub_eq_zero.mp hv
        nlinarith [norm_nonneg (ContinuousLinearMap.adjoint L (bF j)),
          norm_nonneg (ContinuousLinearMap.adjoint L (bF j₀))]
    · dsimp only
      let B : TangentSpace J (φ x) →L[ℝ] TangentSpace J (φ x) →L[ℝ] ℝ :=
        (innerSL ℝ (bF j)).smulRight (innerSL ℝ (bF k)) +
          (innerSL ℝ (bF k)).smulRight (innerSL ℝ (bF j))
      have hB_app (v w : TangentSpace J (φ x)) :
          B v w = ⟪bF j, v⟫_ℝ * ⟪bF k, w⟫_ℝ + ⟪bF k, v⟫_ℝ * ⟪bF j, w⟫_ℝ := by simp [B, mul_comm]
      have hBtr : ∑ l, B (bF l) (bF l) = 0 := Finset.sum_eq_zero fun l _ ↦ by
        rw [hB_app]
        by_cases hlj : l = j
        · subst hlj; rw [bF.orthonormal.2 hjk.symm, mul_zero, zero_mul, add_zero]
        · rw [bF.orthonormal.2 (Ne.symm hlj), zero_mul, mul_zero, add_zero]
      have hv := hB_vanish B (fun v w ↦ by simp only [hB_app]; ring) hBtr
      simp only [hB_app, Finset.sum_add_distrib] at hv
      rw [hparseval, hparseval] at hv
      linarith [real_inner_comm (ContinuousLinearMap.adjoint L (bF k))
        (ContinuousLinearMap.adjoint L (bF j))]

/-- **The Fuglede–Ishihara Theorem.** On Riemannian manifolds where the boundaryless target `(N, h)`
admits local harmonic two-jets, a `C²` map `φ : M → N` is a harmonic morphism if and only if `φ` is
both a harmonic map (`τ(φ) = 0`) and horizontally weakly conformal. -/
theorem isHarmonicMorphism_iff_isHarmonicMap_and_isHorizontallyWeaklyConformal
    (hjets : AdmitsLocalHarmonicTwoJets J N) {φ : M → N} (hφ : ContMDiff I J 2 φ) :
    IsHarmonicMorphism I J φ ↔
      IsHarmonicMap I J φ ∧ TauCeti.IsHorizontallyWeaklyConformal I J φ :=
  ⟨fun hm ↦ hm.isHarmonicMap_and_isHorizontallyWeaklyConformal hjets hφ,
    fun ⟨hharm, hconf⟩ ↦ hconf.isHarmonicMorphism_of_isHarmonicMap hharm⟩
end FugledeIshiharaEquivalence

section EuclideanTargetEquivalence
variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
/-- **Euclidean-target Fuglede–Ishihara equivalence:** a `C²` map `φ : M → F` into a
finite-dimensional real inner product space is a harmonic morphism iff `φ` is harmonic and
horizontally weakly conformal. -/
theorem isHarmonicMorphism_vectorSpace_iff {φ : M → F} (hφ : ContMDiff I 𝓘(ℝ, F) 2 φ) :
    IsHarmonicMorphism I 𝓘(ℝ, F) φ ↔
      IsHarmonicMap I 𝓘(ℝ, F) φ ∧ TauCeti.IsHorizontallyWeaklyConformal I 𝓘(ℝ, F) φ :=
  isHarmonicMorphism_iff_isHarmonicMap_and_isHorizontallyWeaklyConformal
    admitsLocalHarmonicTwoJets_modelSpace hφ

/-- **Componentwise Euclidean-target Fuglede–Ishihara criterion:** given an orthonormal basis `bF`
of `F`, a `C²` map `φ : M → F` is a harmonic morphism iff all components `y ↦ ⟪φ y, bF α⟫_ℝ` have
vanishing `laplaceBeltrami` and `φ` is horizontally weakly conformal. -/
theorem isHarmonicMorphism_vectorSpace_orthonormalBasis_iff {κ : Type*} [Fintype κ]
    (bF : OrthonormalBasis κ ℝ F) {φ : M → F} (hφ : ContMDiff I 𝓘(ℝ, F) 2 φ) :
    IsHarmonicMorphism I 𝓘(ℝ, F) φ ↔
      (∀ x α, laplaceBeltrami I (fun y ↦ ⟪φ y, bF α⟫_ℝ) x = 0) ∧
        TauCeti.IsHorizontallyWeaklyConformal I 𝓘(ℝ, F) φ := by
  rw [isHarmonicMorphism_vectorSpace_iff hφ, isHarmonicMap_vectorSpace_iff bF, and_iff_right hφ]
end EuclideanTargetEquivalence
end Manifold
/-! ### 3. Lichnerowicz's Kähler harmonicity theorem and Riemann-surface harmonic morphisms -/

section SumDerivHelper
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

private lemma mvfderiv_sum_univ {ι : Type*} [Fintype ι] {f : ι → M → ℝ} {x : M}
    (hf : ∀ i, MDiffAt (f i) x) :
    mvfderiv I (fun z ↦ ∑ i, f i z) x = ∑ i, mvfderiv I (f i) x := by
  classical
  have hsum : ∀ s : Finset ι, MDiffAt (fun z ↦ ∑ i ∈ s, f i z) x ∧
      mvfderiv I (fun z ↦ ∑ i ∈ s, f i z) x = ∑ i ∈ s, mvfderiv I (f i) x := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => exact ⟨by simpa using mdifferentiableAt_const (I := I) (c := (0 : ℝ)),
        by ext; simp [mvfderiv_const]⟩
    | @insert a s has ih =>
      have hfn : (fun z ↦ ∑ i ∈ insert a s, f i z) = f a + fun z ↦ ∑ i ∈ s, f i z :=
        funext fun z ↦ Finset.sum_insert has
      refine ⟨hfn ▸ (hf a).add ih.1, ?_⟩
      rw [hfn, mvfderiv_add (hf a) ih.1, Finset.sum_insert has, ih.2]
  exact (hsum Finset.univ).2
end SumDerivHelper

section LichnerowiczKahler
variable {E H M F H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless] [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N] [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
private lemma mapSecondFundamentalForm_apply_frameExpansion {φ : M → N} {x : M}
    (hφ : ContMDiffAt I J 2 φ x) (v : TangentSpace I x) {Y : Π z : M, TangentSpace I z}
    (hY : MDiffAt (T% Y) x)
    {ι : Type*} [Fintype ι] {s : ι → Π y : N, TangentSpace J y} {c : ι → M → ℝ}
    (hs : ∀ i, MDiffAt (T% (s i)) (φ x)) (hc : ∀ i, MDiffAt (c i) x)
    (hexp : ∀ᶠ z in 𝓝 x, mfderiv I J φ z (Y z) = ∑ i, c i z • s i (φ z)) :
    Manifold.mapSecondFundamentalForm I J φ x v (Y x) =
      ∑ i, mvfderiv I (c i) x v • s i (φ x) +
        ∑ i, c i x • leviCivitaConnection J N (s i) (φ x) (mfderiv I J φ x v) -
        mfderiv I J φ x (leviCivitaConnection I M Y x v) := by
  let _ : IsManifold J (minSmoothness ℝ 2) N := IsManifold.of_le (n := ∞) (by simp)
  let bF := Module.finBasis ℝ F
  let Z : Π y : N, TangentSpace J y := fun y ↦ ∑ i, c i x • s i y
  have hZ : MDiffAt (T% Z) (φ x) := by
    simpa [Z, Finset.sum_apply] using MDifferentiableAt.sum_section
      (t := fun i ↦ (fun _ : N ↦ c i x) • s i) (s := Finset.univ)
      (fun i _ ↦ mdifferentiableAt_const.smul_section (hs i))
  have hZY : Z (φ x) = mfderiv I J φ x (Y x) := hexp.self_of_nhds.symm
  have hcov_Z : leviCivitaConnection J N Z (φ x) (mfderiv I J φ x v) =
      ∑ i, c i x • leviCivitaConnection J N (s i) (φ x) (mfderiv I J φ x v) := by
    have hsum := (leviCivitaConnection J N).isCovariantDerivativeOnUniv.sum_smul_const
      (s := Finset.univ) (fun i ↦ c i x) (fun i _ ↦ hs i) (mem_univ (φ x))
    have hZeq : Z = ∑ i, c i x • s i := by ext y; simp [Z, Finset.sum_apply]
    rw [hZeq, hsum, sum_apply]
    simp
  apply (tangentSpaceCastModel J (φ x)).injective
  refine bF.ext_elem fun β ↦ ?_
  let u : N → ℝ := fun y ↦ (bF.coord β).toContinuousLinearMap (extChartAt J (φ x) y)
  have hu : ContMDiffAt J 𝓘(ℝ) 2 u (φ x) :=
    (bF.coord β).toContinuousLinearMap.contMDiff.contMDiffAt.comp (φ x) contMDiffAt_extChartAt
  have hdu (z : TangentSpace J (φ x)) :
      mvfderiv J u (φ x) z = bF.coord β (tangentSpaceCastModel J (φ x) z) :=
    ((bF.coord β).toContinuousLinearMap.mvfderiv_comp_apply
      (mdifferentiableAt_extChartAt (mem_chart_source H' (φ x))) z).trans
      (congrArg (bF.coord β) (mvfderiv_apply_of_eventuallyEq_extChartAt EventuallyEq.rfl z))
  rw [← bF.coord_apply, ← bF.coord_apply, ← hdu, ← hdu]
  let X := FiberBundle.extend E v
  have hvf := Manifold.mvfderiv_mapSecondFundamentalForm_vectorField hφ hu X hY hZ hZY
  rw [show X x = v from extend_apply_self E v] at hvf
  rw [hvf]
  have hdus_mdiff (i : ι) : MDiffAt (fun y ↦ mvfderiv J u y (s i y)) (φ x) :=
    mdifferentiableAt_mvfderiv_apply hu (by norm_num) (hs i)
  have hev_M : (fun z ↦ mvfderiv J u (φ z) (mfderiv I J φ z (Y z))) =ᶠ[𝓝 x]
      fun z ↦ ∑ i, c i z * mvfderiv J u (φ z) (s i (φ z)) :=
    hexp.mono fun z hz ↦ by simp only [hz, map_sum, map_smul, smul_eq_mul]
  have hφ1 : MDiffAt φ x := hφ.mdifferentiableAt (by norm_num)
  have hm_sum : mvfderiv I (fun z ↦ ∑ i, c i z * mvfderiv J u (φ z) (s i (φ z))) x v =
      ∑ i, (c i x * mvfderiv I (fun z ↦ mvfderiv J u (φ z) (s i (φ z))) x v +
        mvfderiv I (c i) x v * mvfderiv J u (φ x) (s i (φ x))) := by
    rw [mvfderiv_sum_univ (f := fun i z ↦ c i z * mvfderiv J u (φ z) (s i (φ z)))
        (fun i ↦ (hc i).mul ((hdus_mdiff i).comp x hφ1)), sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmul := DFunLike.congr_fun (mvfderiv_mul (hc i) ((hdus_mdiff i).comp x hφ1)) v
    simp only [add_apply, smul_apply, Function.comp_apply, smul_eq_mul] at hmul
    exact hmul.trans (by ring_nf; rfl)
  have hn_sum : mvfderiv J (fun y ↦ mvfderiv J u y (Z y)) (φ x) (mfderiv I J φ x v) =
      ∑ i, c i x * mvfderiv I (fun z ↦ mvfderiv J u (φ z) (s i (φ z))) x v := by
    have hZ_du : (fun y ↦ mvfderiv J u y (Z y)) = fun y ↦ ∑ i, c i x * mvfderiv J u y (s i y) :=
      funext fun y ↦ by simp only [Z, map_sum, map_smul, smul_eq_mul]
    rw [hZ_du, mvfderiv_sum_univ (f := fun i y ↦ c i x * mvfderiv J u y (s i y))
        (fun i ↦ mdifferentiableAt_const.mul (hdus_mdiff i)), sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmul := DFunLike.congr_fun
      (mvfderiv_mul (mdifferentiableAt_const (I := J) (c := c i x)) (hdus_mdiff i))
      (mfderiv I J φ x v)
    simp only [add_apply, smul_apply, mvfderiv_const, zero_apply, smul_eq_mul, mul_zero,
      add_zero] at hmul
    exact hmul.trans (congrArg (c i x * ·) (mvfderiv_comp_apply x (hdus_mdiff i) hφ1 v).symm)
  rw [hev_M.mvfderiv_eq, hm_sum, hn_sum, hcov_Z, map_sub, map_add, map_sum, map_sum]
  simp only [map_smul, smul_eq_mul, Finset.sum_add_distrib]
  ring

/-- **Complex-linearity of `mapSecondFundamentalForm` on Kähler manifolds:** for a `C²`
`(JM, JN)`-pseudoholomorphic map `φ : M → N` between smooth Kähler manifolds (`∇^M JM = 0` and
`∇^N JN = 0`), `(∇ dφ)_x(v, JM_x w) = JN_{φ(x)}((∇ dφ)_x(v, w))`. -/
theorem IsPseudoholomorphic.mapSecondFundamentalForm_apply_right
    {JM : SmoothAlmostComplexStructure I M} {JN : SmoothAlmostComplexStructure J N} {φ : M → N}
    (hhol : IsPseudoholomorphic JM JN φ) (hJM : JM.IsKahlerStructure)
    (hJN : JN.IsKahlerStructure) (hφ : ContMDiff I J 2 φ) (x : M) (v w : TangentSpace I x) :
    Manifold.mapSecondFundamentalForm I J φ x v (JM x w) =
      JN (φ x) (Manifold.mapSecondFundamentalForm I J φ x v w) := by
  let _ : IsManifold J (1 + 1) N := IsManifold.of_le (n := ∞) (by simp)
  let _ : ContMDiffVectorBundle 1 F (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  let bF := Module.finBasis ℝ F
  let eN := trivializationAt F (TangentSpace J) (φ x)
  have hxN : φ x ∈ eN.baseSet := mem_baseSet_trivializationAt' (φ x)
  let Y := FiberBundle.extend E w
  have hYc : CMDiffAt 1 (T% Y) x := FiberBundle.contMDiffAt_extend I E w
  have hY : MDiffAt (T% Y) x := hYc.mdifferentiableAt one_ne_zero
  have hcov_JM : leviCivitaConnection I M (fun z ↦ JM z (Y z)) x v =
      JM x (leviCivitaConnection I M Y x v) := by
    have hh := (leviCivitaConnection I M).hom_apply (leviCivitaConnection I M)
      (JM.toEndomorphism.contMDiff.mdifferentiableAt (x := x) (by simp)) hY v
    rw [hJM.leviCivita_hom_eq_zero x v (Y x)] at hh
    exact sub_eq_zero.mp hh.symm
  have hcov_JN (U : Π y : N, TangentSpace J y) (hU : MDiffAt (T% U) (φ x)) :
      leviCivitaConnection J N (fun y ↦ JN y (U y)) (φ x) (mfderiv I J φ x v) =
        JN (φ x) (leviCivitaConnection J N U (φ x) (mfderiv I J φ x v)) := by
    have hh := (leviCivitaConnection J N).hom_apply (leviCivitaConnection J N)
      (JN.toEndomorphism.contMDiff.mdifferentiableAt (x := φ x) (by simp)) hU (mfderiv I J φ x v)
    rw [hJN.leviCivita_hom_eq_zero (φ x) (mfderiv I J φ x v) (U (φ x))] at hh
    exact sub_eq_zero.mp hh.symm
  have htmap : ContMDiffAt I (J.prod 𝓘(ℝ, F)) 1
      (fun z ↦ TotalSpace.mk' F (φ z) (mfderiv I J φ z (Y z))) x := by
    simpa only [Function.comp_def, tangentMap] using
      ((hφ x).contMDiffAt_tangentMap (m := 1) (by norm_num)).comp x hYc
  let c (α) (z : M) : ℝ := (bF.coord α).toContinuousLinearMap (eN ⟨φ z, mfderiv I J φ z (Y z)⟩).2
  have hc_mdiff (α) : MDiffAt (c α) x :=
    ((bF.coord α).toContinuousLinearMap.contMDiff.contMDiffAt.comp x
      (Bundle.contMDiffAt_totalSpace_iff.mp htmap).2).mdifferentiableAt one_ne_zero
  let F_α (α) := eN.localFrame bF α
  have hF_mdiff (α) : MDiffAt (T% (F_α α)) (φ x) :=
    ((eN.contMDiffOn_localFrame_baseSet 1 bF α).contMDiffAt
      (eN.open_baseSet.mem_nhds hxN)).mdifferentiableAt one_ne_zero
  have hexp : ∀ᶠ z in 𝓝 x, mfderiv I J φ z (Y z) = ∑ α, c α z • F_α α (φ z) := by
    filter_upwards [(hφ x).continuousAt.preimage_mem_nhds (eN.open_baseSet.mem_nhds hxN)] with z hz
    refine (Module.Basis.eq_sum_repr_continuousLinearMapAt_smul_localFrame bF hz
      (mfderiv I J φ z (Y z))).trans (Finset.sum_congr rfl fun α _ ↦ ?_)
    rw [eN.continuousLinearMapAt_apply_of_mem (R := ℝ) hz]; rfl
  have hJN_lin (y : N) (a : TangentSpace J y) : JN y a = JN.toEndomorphism y a := rfl
  have hexp_J : ∀ᶠ z in 𝓝 x, mfderiv I J φ z (JM z (Y z)) =
      ∑ α, c α z • JN (φ z) (F_α α (φ z)) :=
    hexp.mono fun z hz ↦ by
      rw [(hhol.isPseudoholomorphicAt z).mfderiv_apply_commute, hz, hJN_lin, _root_.map_sum]
      exact Finset.sum_congr rfl fun α _ ↦ _root_.map_smul _ _ _
  have h1 := mapSecondFundamentalForm_apply_frameExpansion (hφ x) v hY hF_mdiff hc_mdiff hexp
  have h2 := mapSecondFundamentalForm_apply_frameExpansion (hφ x) v (JM.mdifferentiableAt_apply hY)
    (fun α ↦ JN.mdifferentiableAt_apply (hF_mdiff α)) hc_mdiff hexp_J
  rw [show Y x = w from extend_apply_self E w] at h1 h2
  rw [h1, h2, hcov_JM, (hhol.isPseudoholomorphicAt x).mfderiv_apply_commute]
  simp only [hcov_JN _ (hF_mdiff _), hJN_lin, _root_.map_sub, _root_.map_add, _root_.map_sum,
    _root_.map_smul]

/-- **Anti-invariance of `mapSecondFundamentalForm` under `JM`:** for a `C²`
`(JM, JN)`-pseudoholomorphic map between Kähler manifolds,
`(∇ dφ)_x(JM_x v, JM_x w) = -(∇ dφ)_x(v, w)`. -/
theorem IsPseudoholomorphic.mapSecondFundamentalForm_apply_apply_eq_neg
    {JM : SmoothAlmostComplexStructure I M} {JN : SmoothAlmostComplexStructure J N} {φ : M → N}
    (hhol : IsPseudoholomorphic JM JN φ) (hJM : JM.IsKahlerStructure)
    (hJN : JN.IsKahlerStructure) (hφ : ContMDiff I J 2 φ) (x : M) (v w : TangentSpace I x) :
    Manifold.mapSecondFundamentalForm I J φ x (JM x v) (JM x w) =
      -Manifold.mapSecondFundamentalForm I J φ x v w := by
  rw [hhol.mapSecondFundamentalForm_apply_right hJM hJN hφ,
    Manifold.mapSecondFundamentalForm_symm,
    hhol.mapSecondFundamentalForm_apply_right hJM hJN hφ,
    JN.apply_apply, Manifold.mapSecondFundamentalForm_symm]

/-- Pointwise vanishing of `tensionField` for a `C²` pseudoholomorphic map between Kähler
manifolds. -/
theorem IsPseudoholomorphic.tensionField_eq_zero
    {JM : SmoothAlmostComplexStructure I M} {JN : SmoothAlmostComplexStructure J N} {φ : M → N}
    (hhol : IsPseudoholomorphic JM JN φ) (hJM : JM.IsKahlerStructure)
    (hJN : JN.IsKahlerStructure) (hφ : ContMDiff I J 2 φ) (x : M) :
    Manifold.tensionField I J φ x = 0 := by
  let _ := VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  let eJ : TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace I x :=
    (LinearEquiv.ofLinearMap (JM.toEndomorphism x).toLinearMap (-JM.toEndomorphism x).toLinearMap
      (LinearMap.ext fun u ↦ by simp [JM.apply_apply])
      (LinearMap.ext fun u ↦ by simp [JM.apply_apply])).isometryOfInner
      fun u v ↦ hJM.isRiemannianHermitian.inner_apply x u v
  have h1 := Manifold.tensionField_eq_sum (I := I) (J := J) (φ := φ) b
  have h2 := Manifold.tensionField_eq_sum (I := I) (J := J) (φ := φ) (b.map eJ)
  have hsum_neg : ∑ i, Manifold.mapSecondFundamentalForm I J φ x ((b.map eJ) i) ((b.map eJ) i) =
      -∑ i, Manifold.mapSecondFundamentalForm I J φ x (b i) (b i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact hhol.mapSecondFundamentalForm_apply_apply_eq_neg hJM hJN hφ x (b i) (b i)
  rw [hsum_neg, ← h1] at h2
  exact ext_inner_right ℝ fun u ↦ by
    have hu := congrArg (fun z ↦ ⟪z, u⟫_ℝ) h2
    rw [inner_neg_left] at hu; rw [inner_zero_left]; linarith

/-- **Lichnerowicz's Kähler harmonicity theorem.** Every `C²` `(JM, JN)`-pseudoholomorphic map
`φ : M → N` between smooth Kähler manifolds (`J.Boundaryless`) is a harmonic map (`τ(φ) = 0`). -/
theorem IsPseudoholomorphic.isHarmonicMap
    {JM : SmoothAlmostComplexStructure I M} {JN : SmoothAlmostComplexStructure J N} {φ : M → N}
    (hhol : IsPseudoholomorphic JM JN φ) (hJM : JM.IsKahlerStructure)
    (hJN : JN.IsKahlerStructure) (hφ : ContMDiff I J 2 φ) :
    Manifold.IsHarmonicMap I J φ :=
  Manifold.isHarmonicMap_iff.mpr ⟨hφ, hhol.tensionField_eq_zero hJM hJN hφ⟩
end LichnerowiczKahler

section DimensionTwoAndRiemannSurfaces
variable {E H M F G N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
private noncomputable def orthonormalBasisOfHermitianDimTwo
    {j : SmoothAlmostComplexStructure J N} (hj : j.IsRiemannianHermitian)
    (hdim : Module.finrank ℝ F = 2) (y : N) {e : TangentSpace J y} (he : ‖e‖ = 1) :
    OrthonormalBasis (Fin 2) ℝ (TangentSpace J y) := by
  let _ := VectorBundle.finiteDimensional ℝ F (TangentSpace J) y
  have horth : Orthonormal ℝ ![e, j y e] := by
    rw [orthonormal_iff_ite]; intro a b; fin_cases a <;> fin_cases b
    · simp [he]
    · simp [hj.inner_apply_right, hj.inner_apply_self]
    · simp [hj.inner_apply_self]
    · simp [hj.norm_apply, he]
  exact (basisOfOrthonormalOfCardEqFinrank horth
    (by rw [Fintype.card_fin, finrank_tangentSpace, hdim])).toOrthonormalBasis
    (by simpa using horth)

private lemma orthonormalBasisOfHermitianDimTwo_zero {j : SmoothAlmostComplexStructure J N}
    (hj : j.IsRiemannianHermitian) (hdim : Module.finrank ℝ F = 2) (y : N) {e : TangentSpace J y}
    (he : ‖e‖ = 1) : orthonormalBasisOfHermitianDimTwo hj hdim y he 0 = e := by
  simp [orthonormalBasisOfHermitianDimTwo]

private lemma orthonormalBasisOfHermitianDimTwo_one {j : SmoothAlmostComplexStructure J N}
    (hj : j.IsRiemannianHermitian) (hdim : Module.finrank ℝ F = 2) (y : N) {e : TangentSpace J y}
    (he : ‖e‖ = 1) : orthonormalBasisOfHermitianDimTwo hj hdim y he 1 = j y e := by
  simp [orthonormalBasisOfHermitianDimTwo]

/-- **Automatic Kähler parallelism in real dimension two.** On any two-dimensional smooth
Riemannian manifold (`Module.finrank ℝ F = 2`), every Riemannian-Hermitian almost complex structure
`j` satisfies `∇ j = 0`, hence is a Kähler structure. -/
theorem SmoothAlmostComplexStructure.IsRiemannianHermitian.isKahlerStructure_of_finrank_eq_two
    [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
    {j : SmoothAlmostComplexStructure J N}
    (hj : j.IsRiemannianHermitian) (hdim : Module.finrank ℝ F = 2) : j.IsKahlerStructure := by
  refine ⟨hj, fun y u v ↦ ?_⟩
  let _ := VectorBundle.finiteDimensional ℝ F (TangentSpace J) y
  set cov := leviCivitaConnection J N
  have hmc := (isLeviCivitaConnection_leviCivitaConnection J (M := N)).isMetricCompatible
  by_cases hv : v = 0
  · subst hv; exact (cov.hom cov j.toEndomorphism y u).map_zero
  · have hnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    let e : TangentSpace J y := ‖v‖⁻¹ • v
    have he : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), inv_mul_cancel₀ hnorm]
    let b := orthonormalBasisOfHermitianDimTwo hj hdim y he
    have he0 : ⟪e, cov.hom cov j.toEndomorphism y u e⟫_ℝ = 0 := by
      linarith [hj.inner_hom_left hmc y u e e,
        real_inner_comm e (cov.hom cov j.toEndomorphism y u e)]
    have he1 : ⟪j y e, cov.hom cov j.toEndomorphism y u e⟫_ℝ = 0 := by
      have hs := hj.inner_hom_left hmc y u e (j y e)
      rw [j.hom_apply_apply cov y u e, inner_neg_right, ← hj.inner_apply_left] at hs
      linarith [real_inner_comm (j y e) (cov.hom cov j.toEndomorphism y u e),
        real_inner_comm e (j y (cov.hom cov j.toEndomorphism y u e))]
    have hzero_e : cov.hom cov j.toEndomorphism y u e = 0 := by
      rw [← b.sum_repr' (cov.hom cov j.toEndomorphism y u e), Fin.sum_univ_two,
        orthonormalBasisOfHermitianDimTwo_zero hj hdim y he,
        orthonormalBasisOfHermitianDimTwo_one hj hdim y he,
        he0, he1, zero_smul, zero_smul, add_zero]
    rw [show v = ‖v‖ • e by rw [smul_smul, mul_inv_cancel₀ hnorm, one_smul],
      (cov.hom cov j.toEndomorphism y u).map_smul, hzero_e, smul_zero]

/-- **Horizontal weak conformality into Riemann surfaces.** Every `(JM, j)`-pseudoholomorphic map
`φ : M → N` from a Riemannian-Hermitian manifold `(M, g, JM)` into a two-dimensional
Riemannian-Hermitian manifold `(N, h, j)` (`Module.finrank ℝ F = 2`) is horizontally weakly
conformal. -/
theorem IsPseudoholomorphic.isHorizontallyWeaklyConformal_of_finrank_eq_two
    {JM : SmoothAlmostComplexStructure I M} {j : SmoothAlmostComplexStructure J N} {φ : M → N}
    (hhol : IsPseudoholomorphic JM j φ) (hJM : JM.IsRiemannianHermitian)
    (hj : j.IsRiemannianHermitian) (hdim : Module.finrank ℝ F = 2) :
    IsHorizontallyWeaklyConformal I J φ := by
  have hfin_pos : 0 < Module.finrank ℝ F := by omega
  refine isHorizontallyWeaklyConformal_iff_mfderiv_horizontalDilation.mpr
    (isHorizontallyWeaklyConformalWith_iff.mpr fun x ↦ ?_)
  let _ := VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  let _ := VectorBundle.finiteDimensional ℝ F (TangentSpace J) (φ x)
  refine isHorizontallyWeaklyConformalAtWith_iff.mpr
    ⟨(hhol.isPseudoholomorphicAt x).mdifferentiableAt, ?_⟩
  let e : TangentSpace J (φ x) := stdOrthonormalBasis ℝ (TangentSpace J (φ x))
    ⟨0, by rw [finrank_tangentSpace]; exact hfin_pos⟩
  have he : ‖e‖ = 1 := (stdOrthonormalBasis ℝ (TangentSpace J (φ x))).orthonormal.1 _
  let b := orthonormalBasisOfHermitianDimTwo hj hdim (φ x) he
  have hb0 : b 0 = e := orthonormalBasisOfHermitianDimTwo_zero hj hdim (φ x) he
  have hb1 : b 1 = j (φ x) e := orthonormalBasisOfHermitianDimTwo_one hj hdim (φ x) he
  set L := mfderiv I J φ x
  have hadj_j : ContinuousLinearMap.adjoint L (j (φ x) e) =
      JM x (ContinuousLinearMap.adjoint L e) := ext_inner_right ℝ fun u ↦ calc
    ⟪ContinuousLinearMap.adjoint L (j (φ x) e), u⟫_ℝ
      = ⟪u, ContinuousLinearMap.adjoint L (j (φ x) e)⟫_ℝ := real_inner_comm _ _
    _ = ⟪L u, j (φ x) e⟫_ℝ := ContinuousLinearMap.adjoint_inner_right L u _
    _ = -⟪j (φ x) (L u), e⟫_ℝ := hj.inner_apply_right (φ x) (L u) e
    _ = -⟪L (JM x u), e⟫_ℝ := by rw [← (hhol.isPseudoholomorphicAt x).mfderiv_apply_commute]
    _ = -⟪JM x u, ContinuousLinearMap.adjoint L e⟫_ℝ := by
      rw [ContinuousLinearMap.adjoint_inner_right]
    _ = ⟪u, JM x (ContinuousLinearMap.adjoint L e)⟫_ℝ := by rw [hJM.inner_apply_left, neg_neg]
    _ = ⟪JM x (ContinuousLinearMap.adjoint L e), u⟫_ℝ := real_inner_comm _ _
  have hconf : L.IsHorizontallyWeaklyConformalWith ‖ContinuousLinearMap.adjoint L e‖ := by
    rw [ContinuousLinearMap.isHorizontallyWeaklyConformalWith_iff_orthonormalBasis_adjoint b
      (norm_nonneg _)]
    refine ⟨fun i ↦ ?_, fun i k hik ↦ ?_⟩
    · fin_cases i
      · change ‖ContinuousLinearMap.adjoint L (b 0)‖ = _; rw [hb0]
      · change ‖ContinuousLinearMap.adjoint L (b 1)‖ = _; rw [hb1, hadj_j, hJM.norm_apply]
    · fin_cases i <;> fin_cases k
      · exact (hik rfl).elim
      · change ⟪ContinuousLinearMap.adjoint L (b 0), ContinuousLinearMap.adjoint L (b 1)⟫_ℝ = 0
        rw [hb0, hb1, hadj_j, real_inner_comm, hJM.inner_apply_self]
      · change ⟪ContinuousLinearMap.adjoint L (b 1), ContinuousLinearMap.adjoint L (b 0)⟫_ℝ = 0
        rw [hb1, hb0, hadj_j, hJM.inner_apply_self]
      · exact (hik rfl).elim
  exact ContinuousLinearMap.isHorizontallyWeaklyConformal_iff_horizontalDilation.mp
    (ContinuousLinearMap.isHorizontallyWeaklyConformal_iff.mpr ⟨_, hconf⟩)

/-- **Pseudoholomorphic maps from Kähler manifolds to Riemann surfaces are harmonic morphisms.**
For any `C²` `(JM, j)`-pseudoholomorphic map `φ : M → N` from a smooth Kähler manifold `(M, g, JM)`
into a boundaryless two-dimensional Riemannian-Hermitian manifold `(N, h, j)`
(`Module.finrank ℝ F = 2`), `φ` is simultaneously a harmonic map, horizontally weakly conformal,
and a harmonic morphism. -/
theorem IsPseudoholomorphic.isHarmonicMorphism_of_finrank_eq_two
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)] [J.Boundaryless]
    {JM : SmoothAlmostComplexStructure I M} {j : SmoothAlmostComplexStructure J N} {φ : M → N}
    (hhol : IsPseudoholomorphic JM j φ) (hJM : JM.IsKahlerStructure)
    (hj : j.IsRiemannianHermitian) (hdim : Module.finrank ℝ F = 2) (hφ : ContMDiff I J 2 φ) :
    Manifold.IsHarmonicMap I J φ ∧
      IsHorizontallyWeaklyConformal I J φ ∧
      Manifold.IsHarmonicMorphism I J φ := by
  have hharm := hhol.isHarmonicMap hJM (hj.isKahlerStructure_of_finrank_eq_two hdim) hφ
  have hconf := hhol.isHorizontallyWeaklyConformal_of_finrank_eq_two hJM.isRiemannianHermitian hj
    hdim
  exact ⟨hharm, hconf, hconf.isHarmonicMorphism_of_isHarmonicMap hharm⟩
end DimensionTwoAndRiemannSurfaces

/-! ### 4. Domain-authentic `[Nontrivial]` witnesses -/

section Witnesses
open SmoothAlmostComplexStructure
private lemma isRiemannianHermitian_complex :
    (ofComplexManifold ℂ ℂ).IsRiemannianHermitian := fun z u v ↦ by
  rw [Manifold.inner_tangentSpace_vectorSpace, Manifold.inner_tangentSpace_vectorSpace,
    fromTangentSpace_ofComplexManifold, fromTangentSpace_ofComplexManifold]
  simp [smul_eq_mul, Complex.inner, Complex.mul_re, Complex.mul_im]

/-- The standard Euclidean metric and complex structure on `ℂ` form a smooth Kähler manifold. -/
theorem isKahlerStructure_ofComplexManifold_complex :
    (ofComplexManifold ℂ ℂ).IsKahlerStructure :=
  isRiemannianHermitian_complex.isKahlerStructure_of_finrank_eq_two Complex.finrank_real_complex

/-- **Positive nontrivial witness on `ℂ`:** `z ↦ z ^ 2` is pseudoholomorphic, harmonic,
horizontally weakly conformal with non-constant dilation `z ↦ 2 * ‖z‖`, and a harmonic morphism. -/
theorem isPseudoholomorphic_and_isHarmonicMorphism_complexSq :
    IsPseudoholomorphic (ofComplexManifold ℂ ℂ) (ofComplexManifold ℂ ℂ) (fun z : ℂ ↦ z ^ 2) ∧
      Manifold.IsHarmonicMap 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ ↦ z ^ 2) ∧
      IsHorizontallyWeaklyConformal 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ ↦ z ^ 2) ∧
      Manifold.IsHarmonicMorphism 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ ↦ z ^ 2) := by
  have hhol : IsPseudoholomorphic (ofComplexManifold ℂ ℂ) (ofComplexManifold ℂ ℂ)
      (fun z : ℂ ↦ z ^ 2) :=
    isPseudoholomorphic_ofComplexManifold_iff.mpr
      (((contDiff_id (𝕜 := ℂ) (E := ℂ)).pow 2).contMDiff.mdifferentiable one_ne_zero)
  have hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 2 (fun z : ℂ ↦ z ^ 2) :=
    ((contDiff_id (𝕜 := ℂ) (E := ℂ)).pow 2 |>.restrict_scalars ℝ).contMDiff
  exact ⟨hhol, hhol.isHarmonicMorphism_of_finrank_eq_two
    isKahlerStructure_ofComplexManifold_complex isRiemannianHermitian_complex
    Complex.finrank_real_complex hφ⟩

/-- **Negative witness on `EuclideanSpace ℝ (Fin 2)`:** `planarAnisotropicMap` `(x, y) ↦ (2 * x, y)`
is a smooth harmonic map (`IsHarmonicMap`), yet fails `IsHorizontallyWeaklyConformal` and is
**not** a harmonic morphism (`¬ IsHarmonicMorphism`). -/
theorem isHarmonicMap_and_not_isHarmonicMorphism_planarAnisotropicMap :
    Manifold.IsHarmonicMap 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        planarAnisotropicMap ∧
      ¬ IsHorizontallyWeaklyConformal 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) planarAnisotropicMap ∧
      ¬ Manifold.IsHarmonicMorphism 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) planarAnisotropicMap := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 2
      planarAnisotropicMap := planarAnisotropicMap.contMDiff
  have hharm : Manifold.IsHarmonicMap 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) planarAnisotropicMap := by
    rw [Manifold.isHarmonicMap_vectorSpace_iff b]
    refine ⟨hφ, fun x α ↦ ?_⟩
    let w : EuclideanSpace ℝ (Fin 2) := ContinuousLinearMap.adjoint planarAnisotropicMap (b α)
    have hfn : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪planarAnisotropicMap y, b α⟫_ℝ) = innerSL ℝ w :=
      funext fun y ↦ by
        rw [innerSL_apply_apply, ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
    rw [hfn, Manifold.laplaceBeltrami_eq_sum_hessian _ _ x (stdOrthonormalBasis ℝ _)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hgrad : DifferentiableAt ℝ (∇ (innerSL ℝ w : EuclideanSpace ℝ (Fin 2) → ℝ)) x := by
      rw [show ∇ (innerSL ℝ w : EuclideanSpace ℝ (Fin 2) → ℝ) = fun _ ↦ w from funext fun _ ↦
        ((hasGradientAt_iff_hasFDerivAt (𝕜 := ℝ)).mpr (innerSL ℝ w).hasFDerivAt).gradient]
      exact differentiableAt_const w
    rw [Manifold.hessian_eq_iteratedFDeriv_model_space hgrad, iteratedFDeriv_two_apply,
      show fderiv ℝ (innerSL ℝ w : EuclideanSpace ℝ (Fin 2) → ℝ) = fun _ ↦ innerSL ℝ w from
        funext fun _ ↦ (innerSL ℝ w).fderiv,
      fderiv_const_apply, zero_apply, zero_apply]
  have hnot_conf := not_isHorizontallyWeaklyConformal_planarAnisotropicMap.2
  exact ⟨hharm, hnot_conf,
    fun hmorph ↦ hnot_conf ((Manifold.isHarmonicMorphism_vectorSpace_iff hφ).mp hmorph).2⟩

/-- **Negative pseudoholomorphic witness on `ℂ`:** complex conjugation `star : ℂ → ℂ` is smooth and
conformal (horizontally weakly conformal with constant dilation `1`), yet is **not**
`(ofComplexManifold ℂ ℂ, ofComplexManifold ℂ ℂ)`-pseudoholomorphic. -/
theorem not_isPseudoholomorphic_star_complex :
    ¬ IsPseudoholomorphic (ofComplexManifold ℂ ℂ) (ofComplexManifold ℂ ℂ) (star : ℂ → ℂ) := by
  intro h
  have hcomm := (h.isPseudoholomorphicAt 0).mfderiv_apply_commute
    ((NormedSpace.fromTangentSpace (0 : ℂ)).symm 1)
  have hstar_eq : (star : ℂ → ℂ) = ⇑(Complex.conjCLE.toContinuousLinearMap) := rfl
  have hmf : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (star : ℂ → ℂ) 0 =
      (NormedSpace.fromTangentSpace (star (0 : ℂ))).symm.toContinuousLinearMap.comp
        (Complex.conjCLE.toContinuousLinearMap.comp
          (NormedSpace.fromTangentSpace (0 : ℂ)).toContinuousLinearMap) := by
    rw [mfderiv_eq_fderiv, hstar_eq, Complex.conjCLE.toContinuousLinearMap.fderiv]
  rw [hmf] at hcomm
  have hval := congrArg (NormedSpace.fromTangentSpace (star (0 : ℂ))) hcomm
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, fromTangentSpace_ofComplexManifold, smul_eq_mul,
    mul_one] at hval
  change (starRingEnd ℂ) Complex.I = Complex.I * (starRingEnd ℂ) 1 at hval
  rw [Complex.conj_I, map_one, mul_one] at hval
  have him := congrArg Complex.im hval
  norm_num at him
end Witnesses
end TauCeti
end
