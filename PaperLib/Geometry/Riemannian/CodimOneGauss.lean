/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.SecondFundamentalForm
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Bounds
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Family
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.OperatorTrace
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.RicciBounds
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Trace

import PaperLib.Geometry.Riemannian.SubmanifoldGeometry
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Codimension-One Scalar Second Fundamental Form and Traced Gauss Equations

Scalar second fundamental form, mean curvature, squared Hilbert--Schmidt norm, traceless second
fundamental form, ambient orthonormal basis extension, gradient and Laplace--Beltrami
decompositions, and the curved-ambient traced Gauss scalar curvature equation for codimension-one
isometric immersions $\varphi : M \to N$ between finite-dimensional Riemannian manifolds.

We use the outward-normal / shape-operator sign convention (matching O'Neill and Sun): for a unit
normal vector $\nu \in (d\varphi_x(T_x M))^\perp$,
$A_\nu(u, v) = -\langle \mathrm{II}_\varphi(x)(u, v), \nu \rangle$,
so that $\mathrm{II}_\varphi(x)(u, v) = -A_\nu(u, v)\nu$ in codimension one. On the unit sphere
$S^d \hookrightarrow \mathbb{R}^{d+1}$ with outward normal $\nu = p$, this yields
$A(u, v) = \langle u, v \rangle$, $H = d$, $|A|^2 = d$, and $|\mathring{A}|^2 = 0$.

## Main declarations

All public declarations live in `TauCeti.Manifold`:
- `eq_inner_smul_of_finrank_orthogonal_eq_one`, `finrank_orthogonal_range_mfderiv_eq_one_iff`:
  codimension-one normal-space collinearity and dimension equivalence.
- `scalarSecondFundamentalForm`, `scalarSecondFundamentalFormBilin`,
  `manifoldSecondFundamentalForm_eq_neg_scalar_smul`,
  `inner_manifoldSecondFundamentalForm_eq_scalar_mul`: scalar second fundamental form and
  codimension-one vector factorization.
- `scalarMeanCurvature`, `scalarMeanCurvature_eq_sum`, `scalarSecondFundamentalFormNormSq`,
  `scalarSecondFundamentalFormNormSq_eq_sum`, `tracelessSecondFundamentalForm`,
  `tracelessSecondFundamentalFormNormSq`: basis-independent mean curvature, Hilbert--Schmidt
  squared norm, and traceless part.
- `scalarSecondFundamentalFormNormSq_eq_traceless_add`,
  `sq_scalarMeanCurvature_le_finrank_mul_normSq`, `sq_scalarMeanCurvature_div_le_normSq`,
  `sq_scalarMeanCurvature_div_eq_normSq_iff`: Pythagorean trace decomposition,
  Newton--Cauchy--Schwarz inequality, and totally umbilical equality characterization.
- `codimOneAmbientOrthonormalBasis`: ambient orthonormal basis extension indexed by `Option ι`.
- `mgradient_eq_mfderiv_add_inner_smul_of_codim_one`,
  `norm_sq_mgradient_eq_tangential_add_normal_sq`,
  `laplaceBeltrami_ambient_eq_tangential_add_hessian_add_meanCurvature`: codimension-one gradient
  and Laplace--Beltrami decompositions.
- `ricciTensor_ambient_normal_eq_sum`,
  `scalarCurvature_submanifold_eq_ambient_sub_two_ricci_add_sq_sub_normSq`,
  `schoenYau_gauss_identity`: curved-ambient traced Gauss equation and Schoen--Yau rearrangement.
- `scalarMeanCurvature_euclideanSpaceIncl_eq_zero`,
  `scalarSecondFundamentalFormNormSq_euclideanSpaceIncl_eq_zero`, `sphereOutwardNormal`,
  `scalarSecondFundamentalForm_sphere`, `scalarMeanCurvature_sphere`,
  `scalarSecondFundamentalFormNormSq_sphere`, `tracelessSecondFundamentalFormNormSq_sphere`,
  `traced_gauss_witness_sphere_two`: concrete flat hyperplane and round sphere witnesses.
-/

public section

open Bundle CovariantDerivative FiberBundle Function Manifold Metric Module Set
open PaperLib.Geometry.Riemannian
open scoped ContDiff InnerProductSpace Manifold TauCeti Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### 1. Bilinear norm invariance and codimension-one normal collinearity -/

private theorem sum_sq_linearMap_eq {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (b : OrthonormalBasis ι₁ ℝ W) (c : OrthonormalBasis ι₂ ℝ W) (L : W →ₗ[ℝ] ℝ) :
    ∑ i, (L (b i)) ^ 2 = ∑ k, (L (c k)) ^ 2 := by
  classical
  have hrep (i : ι₁) : L (b i) = ∑ k, inner ℝ (c k) (b i) * L (c k) := by
    conv_lhs => rw [← c.sum_repr' (b i)]
    simp only [map_sum, map_smul, smul_eq_mul]
  calc ∑ i, (L (b i)) ^ 2
      = ∑ i, ∑ k, ∑ l, (inner ℝ (c k) (b i) * inner ℝ (c l) (b i)) * (L (c k) * L (c l)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [sq, hrep i, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
    _ = ∑ k, ∑ l, (∑ i, inner ℝ (b i) (c k) * inner ℝ (c l) (b i)) * (L (c k) * L (c l)) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [real_inner_comm (c k) (b i)]
    _ = ∑ k, ∑ l, inner ℝ (c l) (c k) * (L (c k) * L (c l)) := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          congr 1
          simpa only [mul_comm (inner ℝ (c l) (b _))] using
            b.sum_inner_mul_inner (c l) (c k)
    _ = ∑ k, (L (c k)) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_eq_single k]
          · rw [real_inner_self_eq_norm_sq, c.orthonormal.1 k, one_pow, one_mul, sq]
          · intro l _ hlk; rw [c.orthonormal.2 hlk, zero_mul]
          · intro hk; exact (hk (Finset.mem_univ k)).elim

private theorem sum_sum_sq_bilinForm_eq {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (b : OrthonormalBasis ι₁ ℝ W) (c : OrthonormalBasis ι₂ ℝ W) (B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) :
    ∑ i, ∑ j, (B (b i) (b j)) ^ 2 = ∑ k, ∑ l, (B (c k) (c l)) ^ 2 :=
  calc ∑ i, ∑ j, (B (b i) (b j)) ^ 2
      = ∑ i, ∑ l, (B (b i) (c l)) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ sum_sq_linearMap_eq b c (B (b i))
    _ = ∑ l, ∑ i, (B (b i) (c l)) ^ 2 := Finset.sum_comm
    _ = ∑ l, ∑ k, (B (c k) (c l)) ^ 2 :=
          Finset.sum_congr rfl fun l _ ↦ sum_sq_linearMap_eq b c (B.flip (c l))
    _ = ∑ k, ∑ l, (B (c k) (c l)) ^ 2 := Finset.sum_comm

/-- Any unit vector `ν` in a 1-dimensional orthogonal complement `Kᗮ` spans `Kᗮ`, so every
`w ∈ Kᗮ` satisfies `w = ⟪w, ν⟫ • ν`. -/
theorem eq_inner_smul_of_finrank_orthogonal_eq_one
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {K : Submodule ℝ V} (hdim : Module.finrank ℝ Kᗮ = 1)
    {ν : V} (hν_mem : ν ∈ Kᗮ) (hν_norm : ‖ν‖ = 1) {w : V} (hw : w ∈ Kᗮ) :
    w = inner ℝ w ν • ν := by
  have hν_ne : (⟨ν, hν_mem⟩ : Kᗮ) ≠ 0 := fun h ↦ by
    have h0 : ν = 0 := congrArg Subtype.val h
    rw [h0, norm_zero] at hν_norm; norm_num at hν_norm
  have htop : (ℝ ∙ (⟨ν, hν_mem⟩ : Kᗮ)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hν_ne, hdim])
  obtain ⟨c, hc⟩ :=
    Submodule.mem_span_singleton.mp (show (⟨w, hw⟩ : Kᗮ) ∈ _ by rw [htop]; trivial)
  have hcw : c • ν = w := congrArg Subtype.val hc
  rw [← hcw, real_inner_smul_left, real_inner_self_eq_norm_sq, hν_norm, one_pow, mul_one]

/-- For an isometric immersion `φ : M → N`, the normal space `(range (dφ_x))ᗮ` has dimension `1`
if and only if `dim E_N = dim E_M + 1`. -/
theorem finrank_orthogonal_range_mfderiv_eq_one_iff
    {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M]
    {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
    {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
    {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N]
    [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
    {r : ℕ∞ω} {φ : M → N} (hφ : IsIsometricImmersion I_M I_N r φ) (x : M) :
    Module.finrank ℝ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ = 1 ↔
      Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1 := by
  have hsum := Submodule.finrank_add_finrank_orthogonal
    (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)
  rw [LinearMap.finrank_range_of_inj (hφ.mfderiv_injective x),
    TauCeti.finrank_tangentSpace, TauCeti.finrank_tangentSpace] at hsum
  omega

/-! ### 2. Scalar second fundamental form, mean curvature, norm squared, and traceless part -/

section ScalarSecondFundamentalForm

variable
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] (I_M : ModelWithCorners ℝ E_M H_M)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] (I_N : ModelWithCorners ℝ E_N H_N)
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N 2 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
  [IsContMDiffRiemannianBundle I_N 1 E_N (fun y : N ↦ TangentSpace I_N y)]

/-- The **scalar second fundamental form** of `φ : M → N` at `x` with respect to `ν ∈ T_{φ x} N`,
defined with the outward-normal / shape-operator sign convention
$A_\nu(u, v) = -\langle \mathrm{II}_\varphi(x)(u, v), \nu \rangle$. -/
def scalarSecondFundamentalForm (φ : M → N) (x : M) (ν : TangentSpace I_N (φ x))
    (u v : TangentSpace I_M x) : ℝ :=
  -inner ℝ (manifoldSecondFundamentalForm I_M I_N φ x u v) ν

/-- The **scalar mean curvature** $H_\nu(x) = \sum_i A_\nu(e_i, e_i)$ of `φ : M → N` at `x`. -/
def scalarMeanCurvature (φ : M → N) (x : M) (ν : TangentSpace I_N (φ x)) : ℝ :=
  let b := stdOrthonormalBasis ℝ (TangentSpace I_M x)
  ∑ i, scalarSecondFundamentalForm I_M I_N φ x ν (b i) (b i)

/-- The **squared Hilbert--Schmidt norm** $|A_\nu|^2 = \sum_{i,j} A_\nu(e_i, e_j)^2$. -/
def scalarSecondFundamentalFormNormSq (φ : M → N) (x : M) (ν : TangentSpace I_N (φ x)) : ℝ :=
  let b := stdOrthonormalBasis ℝ (TangentSpace I_M x)
  ∑ i, ∑ j, (scalarSecondFundamentalForm I_M I_N φ x ν (b i) (b j)) ^ 2

/-- The **traceless scalar second fundamental form**
$\mathring{A}_\nu(u, v) = A_\nu(u, v) - (H_\nu / d)\langle u, v \rangle$ with $d = \dim M$. -/
def tracelessSecondFundamentalForm (φ : M → N) (x : M) (ν : TangentSpace I_N (φ x))
    (u v : TangentSpace I_M x) : ℝ :=
  scalarSecondFundamentalForm I_M I_N φ x ν u v -
    (scalarMeanCurvature I_M I_N φ x ν / (Module.finrank ℝ E_M : ℝ)) * inner ℝ u v

/-- The **squared Hilbert--Schmidt norm** $|\mathring{A}_\nu|^2$ of the traceless part. -/
def tracelessSecondFundamentalFormNormSq (φ : M → N) (x : M) (ν : TangentSpace I_N (φ x)) : ℝ :=
  let b := stdOrthonormalBasis ℝ (TangentSpace I_M x)
  ∑ i, ∑ j, (tracelessSecondFundamentalForm I_M I_N φ x ν (b i) (b j)) ^ 2

variable {I_M I_N}

theorem scalarSecondFundamentalForm_def (φ : M → N) (x : M) (ν : TangentSpace I_N (φ x))
    (u v : TangentSpace I_M x) :
    scalarSecondFundamentalForm I_M I_N φ x ν u v =
      -inner ℝ (manifoldSecondFundamentalForm I_M I_N φ x u v) ν := by rfl

@[simp] theorem scalarSecondFundamentalForm_zero_normal (φ : M → N) (x : M)
    (u v : TangentSpace I_M x) :
    scalarSecondFundamentalForm I_M I_N φ x 0 u v = 0 := by
  simp [scalarSecondFundamentalForm_def]

@[simp] theorem scalarSecondFundamentalForm_neg_normal (φ : M → N) (x : M)
    (ν : TangentSpace I_N (φ x)) (u v : TangentSpace I_M x) :
    scalarSecondFundamentalForm I_M I_N φ x (-ν) u v =
      -scalarSecondFundamentalForm I_M I_N φ x ν u v := by
  simp [scalarSecondFundamentalForm_def]

/-- The scalar second fundamental form is additive in the normal vector. -/
theorem scalarSecondFundamentalForm_add_normal (φ : M → N) (x : M)
    (ν₁ ν₂ : TangentSpace I_N (φ x)) (u v : TangentSpace I_M x) :
    scalarSecondFundamentalForm I_M I_N φ x (ν₁ + ν₂) u v =
      scalarSecondFundamentalForm I_M I_N φ x ν₁ u v +
        scalarSecondFundamentalForm I_M I_N φ x ν₂ u v := by
  simp only [scalarSecondFundamentalForm_def, inner_add_right]; ring

/-- The scalar second fundamental form is homogeneous in the normal vector. -/
theorem scalarSecondFundamentalForm_smul_normal (φ : M → N) (x : M)
    (c : ℝ) (ν : TangentSpace I_N (φ x)) (u v : TangentSpace I_M x) :
    scalarSecondFundamentalForm I_M I_N φ x (c • ν) u v =
      c * scalarSecondFundamentalForm I_M I_N φ x ν u v := by
  simp only [scalarSecondFundamentalForm_def, real_inner_smul_right]; ring

/-- Symmetry of the scalar second fundamental form for a `C²` map `φ : M → N`. -/
theorem scalarSecondFundamentalForm_symm [I_M.Boundaryless] [T2Space M]
    {φ : M → N} {x : M} (hφ : ContMDiffAt I_M I_N 2 φ x) (ν : TangentSpace I_N (φ x))
    (u v : TangentSpace I_M x) :
    scalarSecondFundamentalForm I_M I_N φ x ν u v =
      scalarSecondFundamentalForm I_M I_N φ x ν v u := by
  rw [scalarSecondFundamentalForm_def, scalarSecondFundamentalForm_def,
    manifoldSecondFundamentalForm_symm hφ u v]

/-- Additivity of the scalar second fundamental form in the first argument for a `C²` map. -/
theorem scalarSecondFundamentalForm_add_left [I_M.Boundaryless] [T2Space M]
    {φ : M → N} {x : M} (hφ : ContMDiffAt I_M I_N 2 φ x) (ν : TangentSpace I_N (φ x))
    (u₁ u₂ v : TangentSpace I_M x) :
    scalarSecondFundamentalForm I_M I_N φ x ν (u₁ + u₂) v =
      scalarSecondFundamentalForm I_M I_N φ x ν u₁ v +
        scalarSecondFundamentalForm I_M I_N φ x ν u₂ v := by
  simp only [scalarSecondFundamentalForm_def, manifoldSecondFundamentalForm_add_left hφ,
    inner_add_left]; ring

/-- Homogeneity of the scalar second fundamental form in the first argument for a `C²` map. -/
theorem scalarSecondFundamentalForm_smul_left [I_M.Boundaryless] [T2Space M]
    {φ : M → N} {x : M} (hφ : ContMDiffAt I_M I_N 2 φ x) (ν : TangentSpace I_N (φ x))
    (a : ℝ) (u v : TangentSpace I_M x) :
    scalarSecondFundamentalForm I_M I_N φ x ν (a • u) v =
      a * scalarSecondFundamentalForm I_M I_N φ x ν u v := by
  simp only [scalarSecondFundamentalForm_def, manifoldSecondFundamentalForm_smul_left hφ,
    real_inner_smul_left]; ring

@[simp] theorem scalarSecondFundamentalForm_zero_left [I_M.Boundaryless] [T2Space M]
    {φ : M → N} {x : M} (hφ : ContMDiffAt I_M I_N 2 φ x) (ν : TangentSpace I_N (φ x))
    (v : TangentSpace I_M x) :
    scalarSecondFundamentalForm I_M I_N φ x ν 0 v = 0 := by
  simp [scalarSecondFundamentalForm_def, manifoldSecondFundamentalForm_zero_left hφ]

/-- Additivity of the scalar second fundamental form in the second argument for a `C²` map. -/
theorem scalarSecondFundamentalForm_add_right [I_M.Boundaryless] [T2Space M]
    {φ : M → N} {x : M} (hφ : ContMDiffAt I_M I_N 2 φ x) (ν : TangentSpace I_N (φ x))
    (u v₁ v₂ : TangentSpace I_M x) :
    scalarSecondFundamentalForm I_M I_N φ x ν u (v₁ + v₂) =
      scalarSecondFundamentalForm I_M I_N φ x ν u v₁ +
        scalarSecondFundamentalForm I_M I_N φ x ν u v₂ := by
  simp only [scalarSecondFundamentalForm_def, manifoldSecondFundamentalForm_add_right hφ,
    inner_add_left]; ring

/-- Homogeneity of the scalar second fundamental form in the second argument for a `C²` map. -/
theorem scalarSecondFundamentalForm_smul_right [I_M.Boundaryless] [T2Space M]
    {φ : M → N} {x : M} (hφ : ContMDiffAt I_M I_N 2 φ x) (ν : TangentSpace I_N (φ x))
    (u : TangentSpace I_M x) (a : ℝ) (v : TangentSpace I_M x) :
    scalarSecondFundamentalForm I_M I_N φ x ν u (a • v) =
      a * scalarSecondFundamentalForm I_M I_N φ x ν u v := by
  simp only [scalarSecondFundamentalForm_def, manifoldSecondFundamentalForm_smul_right hφ,
    real_inner_smul_left]; ring

@[simp] theorem scalarSecondFundamentalForm_zero_right [I_M.Boundaryless] [T2Space M]
    {φ : M → N} {x : M} (hφ : ContMDiffAt I_M I_N 2 φ x) (ν : TangentSpace I_N (φ x))
    (u : TangentSpace I_M x) :
    scalarSecondFundamentalForm I_M I_N φ x ν u 0 = 0 := by
  simp [scalarSecondFundamentalForm_def, manifoldSecondFundamentalForm_zero_right hφ]

variable (I_M I_N) in
/-- The scalar second fundamental form bundled as a real bilinear form on `T_x M`. -/
def scalarSecondFundamentalFormBilin [I_M.Boundaryless] [T2Space M]
    {φ : M → N} {x : M} (hφ : ContMDiffAt I_M I_N 2 φ x) (ν : TangentSpace I_N (φ x)) :
    TangentSpace I_M x →ₗ[ℝ] TangentSpace I_M x →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦ scalarSecondFundamentalForm I_M I_N φ x ν u v
      map_add' := fun v₁ v₂ ↦ scalarSecondFundamentalForm_add_right hφ ν u v₁ v₂
      map_smul' := fun a v ↦ scalarSecondFundamentalForm_smul_right hφ ν u a v }
  map_add' u₁ u₂ := by ext v; exact scalarSecondFundamentalForm_add_left hφ ν u₁ u₂ v
  map_smul' a u := by ext v; exact scalarSecondFundamentalForm_smul_left hφ ν a u v

@[simp] theorem scalarSecondFundamentalFormBilin_apply [I_M.Boundaryless] [T2Space M]
    {φ : M → N} {x : M} (hφ : ContMDiffAt I_M I_N 2 φ x) (ν : TangentSpace I_N (φ x))
    (u v : TangentSpace I_M x) :
    scalarSecondFundamentalFormBilin I_M I_N hφ ν u v =
      scalarSecondFundamentalForm I_M I_N φ x ν u v := by rfl

/-- The bundled scalar second fundamental form is symmetric. -/
theorem scalarSecondFundamentalFormBilin_isSymm [I_M.Boundaryless] [T2Space M]
    {φ : M → N} {x : M} (hφ : ContMDiffAt I_M I_N 2 φ x) (ν : TangentSpace I_N (φ x)) :
    (scalarSecondFundamentalFormBilin I_M I_N hφ ν).IsSymm :=
  ⟨fun u v ↦ scalarSecondFundamentalForm_symm hφ ν u v⟩

/-- In codimension one with unit normal `ν`, `II_φ(x)(u, v) = -A_ν(u, v) • ν`. -/
theorem manifoldSecondFundamentalForm_eq_neg_scalar_smul (φ : M → N) (x : M)
    (hcodim : Module.finrank ℝ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ = 1)
    {ν : TangentSpace I_N (φ x)}
    (hν_mem : ν ∈ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ)
    (hν_norm : ‖ν‖ = 1) (u v : TangentSpace I_M x) :
    manifoldSecondFundamentalForm I_M I_N φ x u v =
      -(scalarSecondFundamentalForm I_M I_N φ x ν u v) • ν := by
  have h := eq_inner_smul_of_finrank_orthogonal_eq_one hcodim hν_mem hν_norm
    (manifoldSecondFundamentalForm_mem_orthogonal φ x u v)
  rw [scalarSecondFundamentalForm_def, neg_neg]; exact h

/-- In codimension one with unit normal `ν`, `⟪II(u, v), II(w, z)⟫ = A_ν(u, v) * A_ν(w, z)`. -/
theorem inner_manifoldSecondFundamentalForm_eq_scalar_mul (φ : M → N) (x : M)
    (hcodim : Module.finrank ℝ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ = 1)
    {ν : TangentSpace I_N (φ x)}
    (hν_mem : ν ∈ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ)
    (hν_norm : ‖ν‖ = 1) (u v w z : TangentSpace I_M x) :
    inner ℝ (manifoldSecondFundamentalForm I_M I_N φ x u v)
        (manifoldSecondFundamentalForm I_M I_N φ x w z) =
      scalarSecondFundamentalForm I_M I_N φ x ν u v *
        scalarSecondFundamentalForm I_M I_N φ x ν w z := by
  rw [manifoldSecondFundamentalForm_eq_neg_scalar_smul φ x hcodim hν_mem hν_norm u v,
    manifoldSecondFundamentalForm_eq_neg_scalar_smul φ x hcodim hν_mem hν_norm w z,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hν_norm, one_pow,
    mul_one, neg_mul_neg]

/-- In codimension one with unit normal `ν`, `‖II_φ(x)(u, v)‖² = A_ν(u, v)²`. -/
theorem norm_sq_manifoldSecondFundamentalForm_eq_scalar_sq (φ : M → N) (x : M)
    (hcodim : Module.finrank ℝ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ = 1)
    {ν : TangentSpace I_N (φ x)}
    (hν_mem : ν ∈ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ)
    (hν_norm : ‖ν‖ = 1) (u v : TangentSpace I_M x) :
    ‖manifoldSecondFundamentalForm I_M I_N φ x u v‖ ^ 2 =
      (scalarSecondFundamentalForm I_M I_N φ x ν u v) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,
    inner_manifoldSecondFundamentalForm_eq_scalar_mul φ x hcodim hν_mem hν_norm, sq]

theorem scalarMeanCurvature_def (φ : M → N) (x : M) (ν : TangentSpace I_N (φ x)) :
    scalarMeanCurvature I_M I_N φ x ν =
      ∑ i, scalarSecondFundamentalForm I_M I_N φ x ν
        (stdOrthonormalBasis ℝ (TangentSpace I_M x) i)
        (stdOrthonormalBasis ℝ (TangentSpace I_M x) i) := by rfl

@[simp] theorem scalarMeanCurvature_zero (φ : M → N) (x : M) :
    scalarMeanCurvature I_M I_N φ x 0 = 0 := by simp [scalarMeanCurvature_def]

@[simp] theorem scalarMeanCurvature_neg (φ : M → N) (x : M) (ν : TangentSpace I_N (φ x)) :
    scalarMeanCurvature I_M I_N φ x (-ν) = -scalarMeanCurvature I_M I_N φ x ν := by
  simp [scalarMeanCurvature_def]

/-- The scalar mean curvature scales linearly with the normal vector. -/
theorem scalarMeanCurvature_smul (φ : M → N) (x : M) (c : ℝ) (ν : TangentSpace I_N (φ x)) :
    scalarMeanCurvature I_M I_N φ x (c • ν) = c * scalarMeanCurvature I_M I_N φ x ν := by
  simp [scalarMeanCurvature_def, scalarSecondFundamentalForm_smul_normal, Finset.mul_sum]

/-- The scalar mean curvature equals the metric trace of `scalarSecondFundamentalFormBilin`. -/
theorem scalarMeanCurvature_eq_bilinFormTrace [I_M.Boundaryless] [T2Space M]
    {φ : M → N} {x : M} (hφ : ContMDiffAt I_M I_N 2 φ x) (ν : TangentSpace I_N (φ x)) :
    scalarMeanCurvature I_M I_N φ x ν =
      LinearMap.BilinMap.metricTrace (scalarSecondFundamentalFormBilin I_M I_N hφ ν) := by
  rw [LinearMap.BilinMap.metricTrace_eq_sum _ (stdOrthonormalBasis ℝ (TangentSpace I_M x)),
    scalarMeanCurvature_def]
  simp only [scalarSecondFundamentalFormBilin_apply]

/-- **Basis independence of scalar mean curvature**: `H = ∑ i, A_ν(c i, c i)` for any orthonormal
basis `c` of `T_x M`. -/
theorem scalarMeanCurvature_eq_sum [I_M.Boundaryless] [T2Space M]
    {ι : Type*} [Fintype ι] {φ : M → N} {x : M} (hφ : ContMDiffAt I_M I_N 2 φ x)
    (ν : TangentSpace I_N (φ x)) (c : OrthonormalBasis ι ℝ (TangentSpace I_M x)) :
    scalarMeanCurvature I_M I_N φ x ν =
      ∑ i, scalarSecondFundamentalForm I_M I_N φ x ν (c i) (c i) := by
  rw [scalarMeanCurvature_eq_bilinFormTrace hφ ν, LinearMap.BilinMap.metricTrace_eq_sum _ c]
  simp only [scalarSecondFundamentalFormBilin_apply]

theorem scalarSecondFundamentalFormNormSq_def (φ : M → N) (x : M) (ν : TangentSpace I_N (φ x)) :
    scalarSecondFundamentalFormNormSq I_M I_N φ x ν =
      ∑ i, ∑ j, (scalarSecondFundamentalForm I_M I_N φ x ν
        (stdOrthonormalBasis ℝ (TangentSpace I_M x) i)
        (stdOrthonormalBasis ℝ (TangentSpace I_M x) j)) ^ 2 := by rfl

/-- The squared Hilbert--Schmidt norm `|A|²` is nonnegative. -/
theorem scalarSecondFundamentalFormNormSq_nonneg (φ : M → N) (x : M)
    (ν : TangentSpace I_N (φ x)) :
    0 ≤ scalarSecondFundamentalFormNormSq I_M I_N φ x ν := by
  rw [scalarSecondFundamentalFormNormSq_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp] theorem scalarSecondFundamentalFormNormSq_zero (φ : M → N) (x : M) :
    scalarSecondFundamentalFormNormSq I_M I_N φ x 0 = 0 := by
  simp [scalarSecondFundamentalFormNormSq_def]

@[simp] theorem scalarSecondFundamentalFormNormSq_neg (φ : M → N) (x : M)
    (ν : TangentSpace I_N (φ x)) :
    scalarSecondFundamentalFormNormSq I_M I_N φ x (-ν) =
      scalarSecondFundamentalFormNormSq I_M I_N φ x ν := by
  simp [scalarSecondFundamentalFormNormSq_def]

/-- The squared norm `|A|²` scales quadratically with the normal vector. -/
theorem scalarSecondFundamentalFormNormSq_smul (φ : M → N) (x : M) (c : ℝ)
    (ν : TangentSpace I_N (φ x)) :
    scalarSecondFundamentalFormNormSq I_M I_N φ x (c • ν) =
      c ^ 2 * scalarSecondFundamentalFormNormSq I_M I_N φ x ν := by
  simp only [scalarSecondFundamentalFormNormSq_def, scalarSecondFundamentalForm_smul_normal,
    mul_pow, ← Finset.mul_sum]

/-- **Basis independence of `|A|²`**: `|A|² = ∑ i, ∑ j, (A_ν(c i, c j))²` for any orthonormal
basis `c` of `T_x M`. -/
theorem scalarSecondFundamentalFormNormSq_eq_sum [I_M.Boundaryless] [T2Space M]
    {ι : Type*} [Fintype ι] {φ : M → N} {x : M} (hφ : ContMDiffAt I_M I_N 2 φ x)
    (ν : TangentSpace I_N (φ x)) (c : OrthonormalBasis ι ℝ (TangentSpace I_M x)) :
    scalarSecondFundamentalFormNormSq I_M I_N φ x ν =
      ∑ i, ∑ j, (scalarSecondFundamentalForm I_M I_N φ x ν (c i) (c j)) ^ 2 := by
  rw [scalarSecondFundamentalFormNormSq_def]
  simpa only [scalarSecondFundamentalFormBilin_apply] using
    sum_sum_sq_bilinForm_eq (stdOrthonormalBasis ℝ (TangentSpace I_M x)) c
      (scalarSecondFundamentalFormBilin I_M I_N hφ ν)

/-- In codimension one with unit normal `ν`, `|A|² = ∑ i, ∑ j, ‖II(c i, c j)‖²`. -/
theorem scalarSecondFundamentalFormNormSq_eq_sum_norm_sq [I_M.Boundaryless] [T2Space M]
    {ι : Type*} [Fintype ι] {φ : M → N} {x : M} (hφ : ContMDiffAt I_M I_N 2 φ x)
    (hcodim : Module.finrank ℝ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ = 1)
    {ν : TangentSpace I_N (φ x)}
    (hν_mem : ν ∈ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ)
    (hν_norm : ‖ν‖ = 1) (c : OrthonormalBasis ι ℝ (TangentSpace I_M x)) :
    scalarSecondFundamentalFormNormSq I_M I_N φ x ν =
      ∑ i, ∑ j, ‖manifoldSecondFundamentalForm I_M I_N φ x (c i) (c j)‖ ^ 2 := by
  rw [scalarSecondFundamentalFormNormSq_eq_sum hφ ν c]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact (norm_sq_manifoldSecondFundamentalForm_eq_scalar_sq φ x hcodim hν_mem hν_norm
    (c i) (c j)).symm

theorem tracelessSecondFundamentalForm_def (φ : M → N) (x : M) (ν : TangentSpace I_N (φ x))
    (u v : TangentSpace I_M x) :
    tracelessSecondFundamentalForm I_M I_N φ x ν u v =
      scalarSecondFundamentalForm I_M I_N φ x ν u v -
        (scalarMeanCurvature I_M I_N φ x ν / (Module.finrank ℝ E_M : ℝ)) * inner ℝ u v := by rfl

@[simp] theorem tracelessSecondFundamentalForm_zero_normal (φ : M → N) (x : M)
    (u v : TangentSpace I_M x) :
    tracelessSecondFundamentalForm I_M I_N φ x 0 u v = 0 := by
  simp [tracelessSecondFundamentalForm_def]

@[simp] theorem tracelessSecondFundamentalForm_neg_normal (φ : M → N) (x : M)
    (ν : TangentSpace I_N (φ x)) (u v : TangentSpace I_M x) :
    tracelessSecondFundamentalForm I_M I_N φ x (-ν) u v =
      -tracelessSecondFundamentalForm I_M I_N φ x ν u v := by
  simp only [tracelessSecondFundamentalForm_def, scalarSecondFundamentalForm_neg_normal,
    scalarMeanCurvature_neg, neg_div]; ring

/-- Symmetry of the traceless second fundamental form for a `C²` map `φ : M → N`. -/
theorem tracelessSecondFundamentalForm_symm [I_M.Boundaryless] [T2Space M]
    {φ : M → N} {x : M} (hφ : ContMDiffAt I_M I_N 2 φ x) (ν : TangentSpace I_N (φ x))
    (u v : TangentSpace I_M x) :
    tracelessSecondFundamentalForm I_M I_N φ x ν u v =
      tracelessSecondFundamentalForm I_M I_N φ x ν v u := by
  rw [tracelessSecondFundamentalForm_def, tracelessSecondFundamentalForm_def,
    scalarSecondFundamentalForm_symm hφ ν u v, real_inner_comm]

theorem tracelessSecondFundamentalFormNormSq_def (φ : M → N) (x : M)
    (ν : TangentSpace I_N (φ x)) :
    tracelessSecondFundamentalFormNormSq I_M I_N φ x ν =
      ∑ i, ∑ j, (tracelessSecondFundamentalForm I_M I_N φ x ν
        (stdOrthonormalBasis ℝ (TangentSpace I_M x) i)
        (stdOrthonormalBasis ℝ (TangentSpace I_M x) j)) ^ 2 := by rfl

/-- The squared norm `|Å|²` of the traceless second fundamental form is nonnegative. -/
theorem tracelessSecondFundamentalFormNormSq_nonneg (φ : M → N) (x : M)
    (ν : TangentSpace I_N (φ x)) :
    0 ≤ tracelessSecondFundamentalFormNormSq I_M I_N φ x ν := by
  rw [tracelessSecondFundamentalFormNormSq_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp] theorem tracelessSecondFundamentalFormNormSq_zero (φ : M → N) (x : M) :
    tracelessSecondFundamentalFormNormSq I_M I_N φ x 0 = 0 := by
  simp [tracelessSecondFundamentalFormNormSq_def]

@[simp] theorem tracelessSecondFundamentalFormNormSq_neg (φ : M → N) (x : M)
    (ν : TangentSpace I_N (φ x)) :
    tracelessSecondFundamentalFormNormSq I_M I_N φ x (-ν) =
      tracelessSecondFundamentalFormNormSq I_M I_N φ x ν := by
  simp [tracelessSecondFundamentalFormNormSq_def]

/-- The trace of `tracelessSecondFundamentalForm` vanishes in every orthonormal basis when
`1 ≤ dim M`. -/
theorem tracelessSecondFundamentalForm_trace_eq_zero [I_M.Boundaryless] [T2Space M]
    {ι : Type*} [Fintype ι] {φ : M → N} {x : M} (hφ : ContMDiffAt I_M I_N 2 φ x)
    (hd : 1 ≤ Module.finrank ℝ E_M) (ν : TangentSpace I_N (φ x))
    (c : OrthonormalBasis ι ℝ (TangentSpace I_M x)) :
    ∑ i, tracelessSecondFundamentalForm I_M I_N φ x ν (c i) (c i) = 0 := by
  have hd_ne : (Module.finrank ℝ E_M : ℝ) ≠ 0 := by positivity
  have hcard : (Fintype.card ι : ℝ) = Module.finrank ℝ E_M := by
    exact_mod_cast (Module.finrank_eq_card_basis c.toBasis).symm.trans
      (TauCeti.finrank_tangentSpace (I := I_M) x)
  simp only [tracelessSecondFundamentalForm_def, Finset.sum_sub_distrib,
    ← scalarMeanCurvature_eq_sum hφ ν c, ← Finset.mul_sum]
  have h1 : ∑ i : ι, inner ℝ (c i) (c i) = (Fintype.card ι : ℝ) := by simp [c.orthonormal.1]
  rw [h1, hcard, div_mul_cancel₀ _ hd_ne, sub_self]

/-- **Basis independence of `|Å|²`**: `|Å|² = ∑ i, ∑ j, (Å_ν(c i, c j))²` for any orthonormal
basis `c` of `T_x M`. -/
theorem tracelessSecondFundamentalFormNormSq_eq_sum [I_M.Boundaryless] [T2Space M]
    {ι : Type*} [Fintype ι] {φ : M → N} {x : M} (hφ : ContMDiffAt I_M I_N 2 φ x)
    (ν : TangentSpace I_N (φ x)) (c : OrthonormalBasis ι ℝ (TangentSpace I_M x)) :
    tracelessSecondFundamentalFormNormSq I_M I_N φ x ν =
      ∑ i, ∑ j, (tracelessSecondFundamentalForm I_M I_N φ x ν (c i) (c j)) ^ 2 := by
  let B : TangentSpace I_M x →ₗ[ℝ] TangentSpace I_M x →ₗ[ℝ] ℝ :=
    scalarSecondFundamentalFormBilin I_M I_N hφ ν -
      (scalarMeanCurvature I_M I_N φ x ν / (Module.finrank ℝ E_M : ℝ)) •
        innerₗ (TangentSpace I_M x)
  have hB (u v : TangentSpace I_M x) :
      B u v = tracelessSecondFundamentalForm I_M I_N φ x ν u v := by
    simp [B, tracelessSecondFundamentalForm_def]
  rw [tracelessSecondFundamentalFormNormSq_def]
  simpa only [hB] using sum_sum_sq_bilinForm_eq (stdOrthonormalBasis ℝ (TangentSpace I_M x)) c B

/-- **Pythagorean trace decomposition**: `|A|² = |Å|² + H² / d` for `1 ≤ dim M`. -/
theorem scalarSecondFundamentalFormNormSq_eq_traceless_add (φ : M → N) (x : M)
    (hd : 1 ≤ Module.finrank ℝ E_M) (ν : TangentSpace I_N (φ x)) :
    scalarSecondFundamentalFormNormSq I_M I_N φ x ν =
      tracelessSecondFundamentalFormNormSq I_M I_N φ x ν +
        (scalarMeanCurvature I_M I_N φ x ν) ^ 2 / (Module.finrank ℝ E_M : ℝ) := by
  set b := stdOrthonormalBasis ℝ (TangentSpace I_M x)
  set d : ℝ := (Module.finrank ℝ E_M : ℝ)
  set H : ℝ := scalarMeanCurvature I_M I_N φ x ν
  have hd_ne : d ≠ 0 := by positivity
  have hcross : ∑ i, ∑ j, scalarSecondFundamentalForm I_M I_N φ x ν (b i) (b j) *
      inner ℝ (b i) (b j) = H := by
    rw [show H = ∑ i, scalarSecondFundamentalForm I_M I_N φ x ν (b i) (b i) by rfl]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
    · intro j _ hji; rw [b.orthonormal.2 hji.symm, mul_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hgram : ∑ i, ∑ j, (inner ℝ (b i) (b j)) ^ 2 = d := by
    have hrow : ∀ i, ∑ j, (inner ℝ (b i) (b j)) ^ 2 = (1 : ℝ) := fun i ↦ by
      rw [Finset.sum_eq_single i]
      · rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, one_pow]
      · intro j _ hji; rw [b.orthonormal.2 hji.symm, zero_pow two_ne_zero]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    dsimp only [d]
    exact_mod_cast TauCeti.finrank_tangentSpace (I := I_M) x
  have hexpand : tracelessSecondFundamentalFormNormSq I_M I_N φ x ν =
      scalarSecondFundamentalFormNormSq I_M I_N φ x ν -
        2 * (H / d) * (∑ i, ∑ j, scalarSecondFundamentalForm I_M I_N φ x ν (b i) (b j) *
          inner ℝ (b i) (b j)) +
        (H / d) ^ 2 * (∑ i, ∑ j, (inner ℝ (b i) (b j)) ^ 2) := by
    rw [tracelessSecondFundamentalFormNormSq_def, scalarSecondFundamentalFormNormSq_def]
    simp only [tracelessSecondFundamentalForm_def, sub_sq, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexpand, hcross, hgram]; field_simp [hd_ne]; ring

/-- **Newton--Cauchy--Schwarz trace inequality**: `H² ≤ d |A|²`, valid in every dimension. -/
theorem sq_scalarMeanCurvature_le_finrank_mul_normSq (φ : M → N) (x : M)
    (ν : TangentSpace I_N (φ x)) :
    (scalarMeanCurvature I_M I_N φ x ν) ^ 2 ≤
      (Module.finrank ℝ E_M : ℝ) * scalarSecondFundamentalFormNormSq I_M I_N φ x ν := by
  by_cases hd : Module.finrank ℝ E_M = 0
  · have hdim : Module.finrank ℝ (TangentSpace I_M x) = 0 := by
      rw [TauCeti.finrank_tangentSpace, hd]
    have hH : scalarMeanCurvature I_M I_N φ x ν = 0 := by
      rw [scalarMeanCurvature_def]; exact Finset.sum_eq_zero fun i _ ↦ Fin.elim0 (hdim ▸ i)
    simp [hH, hd]
  · have hd1 : 1 ≤ Module.finrank ℝ E_M := Nat.one_le_iff_ne_zero.mpr hd
    have hpos : (0 : ℝ) < Module.finrank ℝ E_M := by exact_mod_cast hd1
    have hpyth := scalarSecondFundamentalFormNormSq_eq_traceless_add (I_M := I_M) (I_N := I_N)
      φ x hd1 ν
    have hnn := tracelessSecondFundamentalFormNormSq_nonneg (I_M := I_M) (I_N := I_N) φ x ν
    exact ((div_le_iff₀ hpos).mp (by linarith)).trans_eq (mul_comm _ _)

/-- **Newton--Cauchy--Schwarz trace inequality in division form**: `H² / d ≤ |A|²` for `1 ≤ d`. -/
theorem sq_scalarMeanCurvature_div_le_normSq (φ : M → N) (x : M)
    (hd : 1 ≤ Module.finrank ℝ E_M) (ν : TangentSpace I_N (φ x)) :
    (scalarMeanCurvature I_M I_N φ x ν) ^ 2 / (Module.finrank ℝ E_M : ℝ) ≤
      scalarSecondFundamentalFormNormSq I_M I_N φ x ν := by
  have hpyth := scalarSecondFundamentalFormNormSq_eq_traceless_add (I_M := I_M) (I_N := I_N)
    φ x hd ν
  have hnn := tracelessSecondFundamentalFormNormSq_nonneg (I_M := I_M) (I_N := I_N) φ x ν
  linarith

/-- **Umbilical equality characterization**: for a `C²` map with `1 ≤ dim M`, equality
`H² / d = |A|²` holds iff `A_ν(u, v) = (H / d) ⟪u, v⟫` for all `u, v ∈ T_x M`. -/
theorem sq_scalarMeanCurvature_div_eq_normSq_iff [I_M.Boundaryless] [T2Space M]
    {φ : M → N} {x : M} (hφ : ContMDiffAt I_M I_N 2 φ x)
    (hd : 1 ≤ Module.finrank ℝ E_M) (ν : TangentSpace I_N (φ x)) :
    (scalarMeanCurvature I_M I_N φ x ν) ^ 2 / (Module.finrank ℝ E_M : ℝ) =
        scalarSecondFundamentalFormNormSq I_M I_N φ x ν ↔
      ∀ u v : TangentSpace I_M x,
        scalarSecondFundamentalForm I_M I_N φ x ν u v =
          (scalarMeanCurvature I_M I_N φ x ν / (Module.finrank ℝ E_M : ℝ)) * inner ℝ u v := by
  set b := stdOrthonormalBasis ℝ (TangentSpace I_M x)
  have hpyth := scalarSecondFundamentalFormNormSq_eq_traceless_add (I_M := I_M) (I_N := I_N)
    φ x hd ν
  constructor
  · intro heq u v
    have hzero : tracelessSecondFundamentalFormNormSq I_M I_N φ x ν = 0 := by linarith
    rw [tracelessSecondFundamentalFormNormSq_def] at hzero
    have hbasis : ∀ i j, tracelessSecondFundamentalForm I_M I_N φ x ν (b i) (b j) = 0 := fun i j ↦
      sq_eq_zero_iff.mp <| (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hzero i (Finset.mem_univ i))
        j (Finset.mem_univ j)
    let B : TangentSpace I_M x →ₗ[ℝ] TangentSpace I_M x →ₗ[ℝ] ℝ :=
      scalarSecondFundamentalFormBilin I_M I_N hφ ν -
        (scalarMeanCurvature I_M I_N φ x ν / (Module.finrank ℝ E_M : ℝ)) •
          innerₗ (TangentSpace I_M x)
    have hB : B u v = 0 := by
      conv_lhs => rw [← b.sum_repr' u, ← b.sum_repr' v]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun i _ ↦ mul_eq_zero.mpr <| Or.inr <|
        Finset.sum_eq_zero fun j _ ↦ ?_
      have hji : B (b j) (b i) = 0 := by
        simpa only [B, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
          scalarSecondFundamentalFormBilin_apply, innerₗ_apply_apply,
          ← tracelessSecondFundamentalForm_def] using hbasis j i
      rw [hji, mul_zero]
    have hsub : scalarSecondFundamentalForm I_M I_N φ x ν u v -
        (scalarMeanCurvature I_M I_N φ x ν / (Module.finrank ℝ E_M : ℝ)) * inner ℝ u v = 0 := by
      simpa only [B, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        scalarSecondFundamentalFormBilin_apply, innerₗ_apply_apply] using hB
    linarith
  · intro humb
    have hzero : tracelessSecondFundamentalFormNormSq I_M I_N φ x ν = 0 := by
      rw [tracelessSecondFundamentalFormNormSq_def]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      rw [tracelessSecondFundamentalForm_def, humb (b i) (b j), sub_self, zero_pow two_ne_zero]
    linarith

end ScalarSecondFundamentalForm

/-! ### 3. Codimension-one ambient orthonormal basis extension -/

section AmbientBasisExtension

variable
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]

private theorem orthonormal_codimOne_option {ι : Type*} [Fintype ι] {r : ℕ∞ω}
    {φ : M → N} (hφ : IsIsometricImmersion I_M I_N r φ) (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I_M x))
    {ν : TangentSpace I_N (φ x)}
    (hν_mem : ν ∈ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ)
    (hν_norm : ‖ν‖ = 1) :
    Orthonormal ℝ (fun o : Option ι ↦ match o with
      | some i => mfderiv I_M I_N φ x (b i)
      | none => ν) := by
  refine ⟨fun o ↦ ?_, fun o₁ o₂ hne ↦ ?_⟩
  · cases o with
    | none => exact hν_norm
    | some i => rw [hφ.norm_mfderiv, b.orthonormal.1 i]
  · cases o₁ <;> cases o₂
    · exact (hne rfl).elim
    · rw [real_inner_comm]
      exact Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ _) hν_mem
    · exact Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ _) hν_mem
    · rw [hφ.inner_mfderiv]; exact b.orthonormal.2 fun hij ↦ hne (congrArg some hij)

/-- Extend an orthonormal basis `b` of `T_x M` by a unit normal vector `ν ∈ (range (dφ_x))ᗮ` to
an orthonormal basis of `T_{φ x} N` indexed by `Option ι`, sending `some i ↦ dφ_x(b i)` and
`none ↦ ν`. -/
def codimOneAmbientOrthonormalBasis {ι : Type*} [Fintype ι] {r : ℕ∞ω}
    {φ : M → N} (hφ : IsIsometricImmersion I_M I_N r φ) (x : M)
    (hcodim : Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1)
    (b : OrthonormalBasis ι ℝ (TangentSpace I_M x))
    {ν : TangentSpace I_N (φ x)}
    (hν_mem : ν ∈ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ)
    (hν_norm : ‖ν‖ = 1) :
    OrthonormalBasis (Option ι) ℝ (TangentSpace I_N (φ x)) :=
  have hon := orthonormal_codimOne_option hφ x b hν_mem hν_norm
  have hcard : Fintype.card (Option ι) = Module.finrank ℝ (TangentSpace I_N (φ x)) := by
    rw [Fintype.card_option, ← Module.finrank_eq_card_basis b.toBasis,
      TauCeti.finrank_tangentSpace, TauCeti.finrank_tangentSpace, hcodim]
  (basisOfOrthonormalOfCardEqFinrank hon hcard).toOrthonormalBasis
    (by rwa [coe_basisOfOrthonormalOfCardEqFinrank])

theorem codimOneAmbientOrthonormalBasis_def {ι : Type*} [Fintype ι] {r : ℕ∞ω}
    {φ : M → N} (hφ : IsIsometricImmersion I_M I_N r φ) (x : M)
    (hcodim : Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1)
    (b : OrthonormalBasis ι ℝ (TangentSpace I_M x))
    {ν : TangentSpace I_N (φ x)}
    (hν_mem : ν ∈ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ)
    (hν_norm : ‖ν‖ = 1) (o : Option ι) :
    codimOneAmbientOrthonormalBasis hφ x hcodim b hν_mem hν_norm o =
      match o with
      | some i => mfderiv I_M I_N φ x (b i)
      | none => ν := by
  simp only [codimOneAmbientOrthonormalBasis, Module.Basis.coe_toOrthonormalBasis,
    coe_basisOfOrthonormalOfCardEqFinrank]
  rfl

@[simp] theorem codimOneAmbientOrthonormalBasis_some {ι : Type*} [Fintype ι] {r : ℕ∞ω}
    {φ : M → N} (hφ : IsIsometricImmersion I_M I_N r φ) (x : M)
    (hcodim : Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1)
    (b : OrthonormalBasis ι ℝ (TangentSpace I_M x))
    {ν : TangentSpace I_N (φ x)}
    (hν_mem : ν ∈ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ)
    (hν_norm : ‖ν‖ = 1) (i : ι) :
    codimOneAmbientOrthonormalBasis hφ x hcodim b hν_mem hν_norm (some i) =
      mfderiv I_M I_N φ x (b i) :=
  codimOneAmbientOrthonormalBasis_def hφ x hcodim b hν_mem hν_norm (some i)

@[simp] theorem codimOneAmbientOrthonormalBasis_none {ι : Type*} [Fintype ι] {r : ℕ∞ω}
    {φ : M → N} (hφ : IsIsometricImmersion I_M I_N r φ) (x : M)
    (hcodim : Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1)
    (b : OrthonormalBasis ι ℝ (TangentSpace I_M x))
    {ν : TangentSpace I_N (φ x)}
    (hν_mem : ν ∈ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ)
    (hν_norm : ‖ν‖ = 1) :
    codimOneAmbientOrthonormalBasis hφ x hcodim b hν_mem hν_norm none = ν :=
  codimOneAmbientOrthonormalBasis_def hφ x hcodim b hν_mem hν_norm none

end AmbientBasisExtension

/-! ### 4. Codimension-one gradient and Laplace--Beltrami decompositions -/

section GradientLaplacianCodimOne

variable
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]

/-- **Vector gradient decomposition in codimension one**:
$\nabla^N f(\varphi x) = d\varphi_x(\nabla^M(f \circ \varphi)(x)) +
\langle \nabla^N f(\varphi x), \nu \rangle \nu$. -/
theorem mgradient_eq_mfderiv_add_inner_smul_of_codim_one
    [IsManifold I_M 1 M] [IsManifold I_N 1 N]
    {φ : M → N} (hφ : IsIsometricImmersion I_M I_N 1 φ) {f : N → ℝ} {x : M}
    (hf : MDifferentiableAt I_N 𝓘(ℝ) f (φ x))
    (hcodim : Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1)
    {ν : TangentSpace I_N (φ x)}
    (hν_mem : ν ∈ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ)
    (hν_norm : ‖ν‖ = 1) :
    mgradient I_N f (φ x) =
      mfderiv I_M I_N φ x (mgradient I_M (f ∘ φ) x) +
        inner ℝ (mgradient I_N f (φ x)) ν • ν := by
  let K := LinearMap.range (mfderiv I_M I_N φ x).toLinearMap
  have hdim : Module.finrank ℝ Kᗮ = 1 :=
    (finrank_orthogonal_range_mfderiv_eq_one_iff hφ x).mpr hcodim
  have hdecomp := mgradient_add_starProjection_eq_of_isIsometricImmersion hφ hf
  have horth : inner ℝ (mfderiv I_M I_N φ x (mgradient I_M (f ∘ φ) x)) ν = 0 :=
    Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ _) hν_mem
  have hinner : inner ℝ (Kᗮ.starProjection (mgradient I_N f (φ x))) ν =
      inner ℝ (mgradient I_N f (φ x)) ν := by
    have hsub := congrArg (fun w ↦ inner ℝ w ν) hdecomp
    rw [inner_add_left, horth, zero_add] at hsub
    exact hsub
  have hproj_eq : Kᗮ.starProjection (mgradient I_N f (φ x)) =
      inner ℝ (mgradient I_N f (φ x)) ν • ν := by
    rw [← hinner]
    exact eq_inner_smul_of_finrank_orthogonal_eq_one hdim hν_mem hν_norm
      (Submodule.starProjection_apply_mem Kᗮ (mgradient I_N f (φ x)))
  conv_lhs => rw [← hdecomp]
  exact congrArg (mfderiv I_M I_N φ x (mgradient I_M (f ∘ φ) x) + ·) hproj_eq

/-- **Pythagorean normal-tangential gradient decomposition in codimension one**:
$\|\nabla^N f(\varphi x)\|^2 = \|\nabla^M(f \circ \varphi)(x)\|^2 +
\langle \nabla^N f(\varphi x), \nu \rangle^2$. -/
theorem norm_sq_mgradient_eq_tangential_add_normal_sq
    [IsManifold I_M 1 M] [IsManifold I_N 1 N]
    {φ : M → N} (hφ : IsIsometricImmersion I_M I_N 1 φ) {f : N → ℝ} {x : M}
    (hf : MDifferentiableAt I_N 𝓘(ℝ) f (φ x))
    (hcodim : Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1)
    {ν : TangentSpace I_N (φ x)}
    (hν_mem : ν ∈ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ)
    (hν_norm : ‖ν‖ = 1) :
    ‖mgradient I_N f (φ x)‖ ^ 2 =
      ‖mgradient I_M (f ∘ φ) x‖ ^ 2 + (inner ℝ (mgradient I_N f (φ x)) ν) ^ 2 := by
  have hvec := mgradient_eq_mfderiv_add_inner_smul_of_codim_one hφ hf hcodim hν_mem hν_norm
  have h0 : inner ℝ (mfderiv I_M I_N φ x (mgradient I_M (f ∘ φ) x)) ν = 0 :=
    Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ _) hν_mem
  have horth : inner ℝ (mfderiv I_M I_N φ x (mgradient I_M (f ∘ φ) x))
      (inner ℝ (mgradient I_N f (φ x)) ν • ν) = 0 := by
    rw [real_inner_smul_right, h0, mul_zero]
  conv_lhs => rw [hvec]
  rw [norm_add_sq_real, horth, mul_zero, add_zero, hφ.norm_mfderiv, norm_smul, Real.norm_eq_abs,
    hν_norm, mul_one, sq_abs]

/-- **Ambient-to-tangential Laplace--Beltrami decomposition in codimension one**:
$\Delta^N f(\varphi x) = \Delta^M(f \circ \varphi)(x) + \mathrm{Hess}^N f_{\varphi x}(\nu, \nu) +
H_\nu(x)\langle \nabla^N f(\varphi x), \nu \rangle$. -/
theorem laplaceBeltrami_ambient_eq_tangential_add_hessian_add_meanCurvature
    [I_M.Boundaryless] [T2Space M] [IsManifold I_M ∞ M]
    [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
    [IsManifold I_N 2 N]
    [IsContMDiffRiemannianBundle I_N 1 E_N (fun y : N ↦ TangentSpace I_N y)]
    {φ : M → N} (hφ : IsIsometricImmersion I_M I_N 2 φ) {f : N → ℝ} {x : M}
    (hf : ContMDiffAt I_N 𝓘(ℝ) 2 f (φ x))
    (hcodim : Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1)
    {ν : TangentSpace I_N (φ x)}
    (hν_mem : ν ∈ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ)
    (hν_norm : ‖ν‖ = 1) :
    laplaceBeltrami I_N f (φ x) =
      laplaceBeltrami I_M (f ∘ φ) x +
        hessian I_N f (φ x) ν ν +
        scalarMeanCurvature I_M I_N φ x ν * inner ℝ (mgradient I_N f (φ x)) ν := by
  have hdim : Module.finrank ℝ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ = 1 :=
    (finrank_orthogonal_range_mfderiv_eq_one_iff hφ x).mpr hcodim
  set b := stdOrthonormalBasis ℝ (TangentSpace I_M x)
  set B := codimOneAmbientOrthonormalBasis hφ x hcodim b hν_mem hν_norm
  have hΔN : laplaceBeltrami I_N f (φ x) =
      hessian I_N f (φ x) ν ν +
        ∑ i, hessian I_N f (φ x) (mfderiv I_M I_N φ x (b i)) (mfderiv I_M I_N φ x (b i)) := by
    rw [laplaceBeltrami_eq_sum_hessian I_N f (φ x) B, Fintype.sum_option]; simp [B]
  have hΔM : laplaceBeltrami I_M (f ∘ φ) x =
      ∑ i, hessian I_N f (φ x) (mfderiv I_M I_N φ x (b i)) (mfderiv I_M I_N φ x (b i)) -
        scalarMeanCurvature I_M I_N φ x ν * inner ℝ (mgradient I_N f (φ x)) ν := by
    rw [laplaceBeltrami_eq_sum_hessian I_M (f ∘ φ) x b, scalarMeanCurvature_def, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hessian_comp_isIsometricImmersion hφ hf (b i) (b i),
      manifoldSecondFundamentalForm_eq_neg_scalar_smul φ x hdim hν_mem hν_norm (b i) (b i),
      real_inner_smul_right]
    ring
  linarith

end GradientLaplacianCodimOne

/-! ### 5. Curved-ambient traced Gauss scalar curvature equation and Schoen--Yau identity -/

section TracedGaussEquation

variable
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [T2Space N]
  [IsManifold I_N ∞ N] [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
  [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)]

/-- In codimension one, `Ric_N(ν, ν) = ∑ i, ⟪dφ(b i), R_N(dφ(b i), ν) ν⟫` for any orthonormal
basis `b` of `T_x M`. -/
theorem ricciTensor_ambient_normal_eq_sum {ι : Type*} [Fintype ι] {r : ℕ∞ω}
    {φ : M → N} (hφ : IsIsometricImmersion I_M I_N r φ) (x : M)
    (hcodim : Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1)
    (b : OrthonormalBasis ι ℝ (TangentSpace I_M x))
    {ν : TangentSpace I_N (φ x)}
    (hν_mem : ν ∈ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ)
    (hν_norm : ‖ν‖ = 1) :
    (leviCivitaConnection I_N N).ricciTensor (φ x) ν ν =
      ∑ i, inner ℝ (mfderiv I_M I_N φ x (b i))
        ((leviCivitaConnection I_N N).curvatureTensor (φ x)
          (mfderiv I_M I_N φ x (b i)) ν ν) := by
  set B := codimOneAmbientOrthonormalBasis hφ x hcodim b hν_mem hν_norm
  rw [(leviCivitaConnection I_N N).ricciTensor_eq_sum_inner (φ x) B ν ν, Fintype.sum_option]
  have hdiag : (leviCivitaConnection I_N N).curvatureTensor (φ x) ν ν ν = 0 := by
    have h0 := congrArg (fun L ↦ L ν)
      ((leviCivitaConnection I_N N).curvatureTensor_antisymm (φ x) ν ν)
    simp only [LinearMap.neg_apply] at h0
    exact (smul_right_injective _ (two_ne_zero : (2 : ℝ) ≠ 0)) (by
      change (2 : ℝ) • _ = (2 : ℝ) • 0
      rw [two_smul, smul_zero]; exact eq_neg_iff_add_eq_zero.mp h0)
  simp only [B, codimOneAmbientOrthonormalBasis_none, codimOneAmbientOrthonormalBasis_some,
    hdiag, inner_zero_right, zero_add]

variable [FiniteDimensional ℝ E_M] [T2Space M] [I_M.Boundaryless] [IsManifold I_M ∞ M]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]

/-- **Curved-ambient traced Gauss scalar curvature equation** for a codimension-one `C³` isometric
immersion `φ : M → N` with unit normal `ν`:
`Sc_M(x) = Sc_N(φ x) - 2 Ric_N(ν, ν) + H² - |A|²`. -/
theorem scalarCurvature_submanifold_eq_ambient_sub_two_ricci_add_sq_sub_normSq
    {φ : M → N} (hφ : IsIsometricImmersion I_M I_N 3 φ) (x : M)
    (hcodim : Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1)
    {ν : TangentSpace I_N (φ x)}
    (hν_mem : ν ∈ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ)
    (hν_norm : ‖ν‖ = 1) :
    (leviCivitaConnection I_M M).scalarCurvature x =
      (leviCivitaConnection I_N N).scalarCurvature (φ x) -
        2 * (leviCivitaConnection I_N N).ricciTensor (φ x) ν ν +
        (scalarMeanCurvature I_M I_N φ x ν) ^ 2 -
        scalarSecondFundamentalFormNormSq I_M I_N φ x ν := by
  have hφ2 : ContMDiffAt I_M I_N 2 φ x := (hφ.contMDiff.of_le (by norm_num)).contMDiffAt
  have hdim : Module.finrank ℝ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ = 1 :=
    (finrank_orthogonal_range_mfderiv_eq_one_iff hφ x).mpr hcodim
  set b := stdOrthonormalBasis ℝ (TangentSpace I_M x)
  set B := codimOneAmbientOrthonormalBasis hφ x hcodim b hν_mem hν_norm
  have hcov := isMetricCompatible_leviCivitaConnection (M := N) I_N
  have ht := torsion_leviCivitaConnection_eq_zero (M := N) I_N
  have hRic := ricciTensor_ambient_normal_eq_sum hφ x hcodim b hν_mem hν_norm
  have hswap (w : TangentSpace I_N (φ x)) :
      inner ℝ ν ((leviCivitaConnection I_N N).curvatureTensor (φ x) ν w w) =
        inner ℝ w ((leviCivitaConnection I_N N).curvatureTensor (φ x) w ν ν) := by
    rw [real_inner_comm _ ν, hcov.inner_curvatureTensor_swap_pairs ht (φ x) ν w w ν,
      real_inner_comm]
  have hScN : (leviCivitaConnection I_N N).scalarCurvature (φ x) =
      2 * (leviCivitaConnection I_N N).ricciTensor (φ x) ν ν +
        ∑ j, ∑ k, inner ℝ ((leviCivitaConnection I_N N).curvatureTensor (φ x)
          (mfderiv I_M I_N φ x (b k)) (mfderiv I_M I_N φ x (b j))
          (mfderiv I_M I_N φ x (b j))) (mfderiv I_M I_N φ x (b k)) := by
    rw [(leviCivitaConnection I_N N).scalarCurvature_eq_sum_inner_curvatureTensor (φ x) B,
      Fintype.sum_option]
    have hnone : ∑ k, inner ℝ (B k) ((leviCivitaConnection I_N N).curvatureTensor (φ x)
        (B k) (B none) (B none)) = (leviCivitaConnection I_N N).ricciTensor (φ x) ν ν := by
      rw [codimOneAmbientOrthonormalBasis_none,
        (leviCivitaConnection I_N N).ricciTensor_eq_sum_inner (φ x) B ν ν]
    have hsome : ∑ j, ∑ k, inner ℝ (B k) ((leviCivitaConnection I_N N).curvatureTensor (φ x)
          (B k) (B (some j)) (B (some j))) =
        (leviCivitaConnection I_N N).ricciTensor (φ x) ν ν +
          ∑ j, ∑ k, inner ℝ ((leviCivitaConnection I_N N).curvatureTensor (φ x)
            (mfderiv I_M I_N φ x (b k)) (mfderiv I_M I_N φ x (b j))
            (mfderiv I_M I_N φ x (b j))) (mfderiv I_M I_N φ x (b k)) := by
      have hsplit (j : Fin (Module.finrank ℝ (TangentSpace I_M x))) :
          ∑ k, inner ℝ (B k) ((leviCivitaConnection I_N N).curvatureTensor (φ x)
            (B k) (B (some j)) (B (some j))) =
          inner ℝ (mfderiv I_M I_N φ x (b j)) ((leviCivitaConnection I_N N).curvatureTensor (φ x)
            (mfderiv I_M I_N φ x (b j)) ν ν) +
          ∑ k, inner ℝ ((leviCivitaConnection I_N N).curvatureTensor (φ x)
            (mfderiv I_M I_N φ x (b k)) (mfderiv I_M I_N φ x (b j))
            (mfderiv I_M I_N φ x (b j))) (mfderiv I_M I_N φ x (b k)) := by
        rw [Fintype.sum_option]
        simp only [B, codimOneAmbientOrthonormalBasis_none,
          codimOneAmbientOrthonormalBasis_some, hswap]
        exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ ↦ real_inner_comm _ _)
      simp only [hsplit, Finset.sum_add_distrib, ← hRic]
    rw [hnone, hsome]; ring
  have hHsq : ∑ j, ∑ k, scalarSecondFundamentalForm I_M I_N φ x ν (b j) (b j) *
      scalarSecondFundamentalForm I_M I_N φ x ν (b k) (b k) =
      (scalarMeanCurvature I_M I_N φ x ν) ^ 2 := by
    rw [scalarMeanCurvature_def, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm
  have hAsq : ∑ j, ∑ k, scalarSecondFundamentalForm I_M I_N φ x ν (b k) (b j) *
      scalarSecondFundamentalForm I_M I_N φ x ν (b j) (b k) =
      scalarSecondFundamentalFormNormSq I_M I_N φ x ν := by
    rw [scalarSecondFundamentalFormNormSq_def, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [scalarSecondFundamentalForm_symm hφ2 ν (b j) (b k), sq]
  have hScM : (leviCivitaConnection I_M M).scalarCurvature x =
      (∑ j, ∑ k, inner ℝ ((leviCivitaConnection I_N N).curvatureTensor (φ x)
        (mfderiv I_M I_N φ x (b k)) (mfderiv I_M I_N φ x (b j))
        (mfderiv I_M I_N φ x (b j))) (mfderiv I_M I_N φ x (b k))) +
      (scalarMeanCurvature I_M I_N φ x ν) ^ 2 -
      scalarSecondFundamentalFormNormSq I_M I_N φ x ν := by
    rw [(leviCivitaConnection I_M M).scalarCurvature_eq_sum_inner_curvatureTensor x b,
      ← hHsq, ← hAsq, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [real_inner_comm _ (b k),
      inner_curvatureTensor_eq_ambient_add_secondFundamentalForm hφ x (b k) (b j) (b j) (b k),
      inner_manifoldSecondFundamentalForm_eq_scalar_mul φ x hdim hν_mem hν_norm,
      inner_manifoldSecondFundamentalForm_eq_scalar_mul φ x hdim hν_mem hν_norm]
  linarith

/-- **Schoen--Yau rearrangement** of the traced Gauss equation:
`|A|² + Ric_N(ν, ν) = (1 / 2) * (|A|² + H² + Sc_N(φ x) - Sc_M(x))`. -/
theorem schoenYau_gauss_identity
    {φ : M → N} (hφ : IsIsometricImmersion I_M I_N 3 φ) (x : M)
    (hcodim : Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1)
    {ν : TangentSpace I_N (φ x)}
    (hν_mem : ν ∈ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ)
    (hν_norm : ‖ν‖ = 1) :
    scalarSecondFundamentalFormNormSq I_M I_N φ x ν +
        (leviCivitaConnection I_N N).ricciTensor (φ x) ν ν =
      (1 / 2 : ℝ) * (scalarSecondFundamentalFormNormSq I_M I_N φ x ν +
        (scalarMeanCurvature I_M I_N φ x ν) ^ 2 +
        (leviCivitaConnection I_N N).scalarCurvature (φ x) -
        (leviCivitaConnection I_M M).scalarCurvature x) := by
  have h := scalarCurvature_submanifold_eq_ambient_sub_two_ricci_add_sq_sub_normSq
    hφ x hcodim hν_mem hν_norm
  linarith

end TracedGaussEquation

/-! ### 6. Concrete `[Nontrivial]` witnesses -/

section ConcreteWitnesses

/-- **Flat hyperplane witness**: for `ℝ¹ ↪ ℝ²`, the scalar second fundamental form vanishes. -/
theorem scalarSecondFundamentalForm_euclideanSpaceIncl_eq_zero
    (x : EuclideanSpace ℝ (Fin 1))
    (ν : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (euclideanSpaceIncl 1 2 x))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) x) :
    scalarSecondFundamentalForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (euclideanSpaceIncl 1 2) x ν u v = 0 := by
  rw [scalarSecondFundamentalForm_def, manifoldSecondFundamentalForm_euclideanSpaceIncl_eq_zero,
    inner_zero_left, neg_zero]

/-- **Flat hyperplane witness**: for `ℝ¹ ↪ ℝ²`, the scalar mean curvature vanishes identically. -/
theorem scalarMeanCurvature_euclideanSpaceIncl_eq_zero
    (x : EuclideanSpace ℝ (Fin 1))
    (ν : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (euclideanSpaceIncl 1 2 x)) :
    scalarMeanCurvature 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (euclideanSpaceIncl 1 2) x ν = 0 := by
  simp [scalarMeanCurvature_def, scalarSecondFundamentalForm_euclideanSpaceIncl_eq_zero]

/-- **Flat hyperplane witness**: for `ℝ¹ ↪ ℝ²`, the squared norm `|A|²` vanishes identically. -/
theorem scalarSecondFundamentalFormNormSq_euclideanSpaceIncl_eq_zero
    (x : EuclideanSpace ℝ (Fin 1))
    (ν : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (euclideanSpaceIncl 1 2 x)) :
    scalarSecondFundamentalFormNormSq 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (euclideanSpaceIncl 1 2) x ν = 0 := by
  simp [scalarSecondFundamentalFormNormSq_def,
    scalarSecondFundamentalForm_euclideanSpaceIncl_eq_zero]

/-- The outward unit normal vector `p ∈ T_p ℝ^{d+1}` of the round unit sphere
`S^d ↪ ℝ^{d+1}`. -/
def sphereOutwardNormal (d : ℕ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) (p : EuclideanSpace ℝ (Fin (d + 1))) :=
  (NormedSpace.fromTangentSpace (p : EuclideanSpace ℝ (Fin (d + 1)))).symm
    (p : EuclideanSpace ℝ (Fin (d + 1)))

theorem sphereOutwardNormal_def (d : ℕ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    sphereOutwardNormal d p =
      (NormedSpace.fromTangentSpace (p : EuclideanSpace ℝ (Fin (d + 1)))).symm
        (p : EuclideanSpace ℝ (Fin (d + 1))) := by rfl

/-- The outward normal vector of `S^d ↪ ℝ^{d+1}` has unit norm. -/
@[simp] theorem norm_sphereOutwardNormal (d : ℕ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    ‖sphereOutwardNormal d p‖ = 1 := by
  rw [sphereOutwardNormal_def, norm_eq_sqrt_real_inner, inner_tangentSpace_vectorSpace]
  simp only [ContinuousLinearEquiv.apply_symm_apply, ← norm_eq_sqrt_real_inner,
    mem_sphere_zero_iff_norm.mp p.property]

/-- The outward normal vector of `S^d ↪ ℝ^{d+1}` lies in the normal space `(range (dι_p))ᗮ`. -/
theorem sphereOutwardNormal_mem_orthogonal (d : ℕ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    sphereOutwardNormal d p ∈
      (LinearMap.range (mfderiv (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)))
        ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 →
          EuclideanSpace ℝ (Fin (d + 1))) p).toLinearMap)ᗮ := by
  rw [Submodule.mem_orthogonal]; rintro _ ⟨v, rfl⟩
  change inner ℝ (mfderiv (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) Subtype.val p v)
    (sphereOutwardNormal d p) = 0
  rw [inner_tangentSpace_vectorSpace, sphereOutwardNormal_def,
    ContinuousLinearEquiv.apply_symm_apply, real_inner_comm]
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact TauCeti.inner_coe_mvfderiv_subtypeVal_sphere (n := d) p v

private theorem manifoldSecondFundamentalForm_sphere_diag (d : ℕ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) (u : TangentSpace (𝓡 d) p) :
    manifoldSecondFundamentalForm (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)))
        ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 →
          EuclideanSpace ℝ (Fin (d + 1))) p u u =
      -(‖u‖ ^ 2) • sphereOutwardNormal d p := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  set ι : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 →
      EuclideanSpace ℝ (Fin (d + 1)) := Subtype.val
  have hι : IsIsometricImmersion (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) ω ι :=
    (isIsometricEmbedding_coe_sphere_euclideanSpace d).isIsometricImmersion
  set r : ℝ := ‖u‖
  let b : EuclideanSpace ℝ (Fin (d + 1)) := mvfderiv (𝓡 d) ι p u
  let V : Π y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, TangentSpace (𝓡 d) y :=
    fun y ↦ mgradient (𝓡 d) (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
      inner ℝ b (z : EuclideanSpace ℝ (Fin (d + 1)))) y
  have hheight : ContMDiff (𝓡 d) 𝓘(ℝ) ω
      (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
        inner ℝ b (z : EuclideanSpace ℝ (Fin (d + 1)))) :=
    (innerSL ℝ b).contDiff.contMDiff.comp contMDiff_coe_sphere
  have hV_md : MDifferentiableAt (𝓡 d) (𝓡 d).tangent (T% V) p :=
    (contMDiff_mgradient (I := 𝓡 d) (n := ∞) (hheight.of_le le_top) p).mdifferentiableAt (by simp)
  have hVp : V p = u := by
    apply hι.mfderiv_injective p
    change (NormedSpace.fromTangentSpace (ι p)).symm (mvfderiv (𝓡 d) ι p (V p)) =
      (NormedSpace.fromTangentSpace (ι p)).symm (mvfderiv (𝓡 d) ι p u)
    congr 1
    rw [TauCeti.mvfderiv_coe_mgradient_inner_coe_sphere, real_inner_comm,
      TauCeti.inner_coe_mvfderiv_subtypeVal_sphere, zero_smul, sub_zero]
  have hV_amb : (fun y ↦ mvfderiv (𝓡 d) ι y (V y)) =
      fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
        b - inner ℝ b (y : EuclideanSpace ℝ (Fin (d + 1))) •
          (y : EuclideanSpace ℝ (Fin (d + 1))) :=
    funext fun y ↦ TauCeti.mvfderiv_coe_mgradient_inner_coe_sphere b y
  have hD : mvfderiv (𝓡 d) (fun y ↦ mvfderiv (𝓡 d) ι y (V y)) p u =
      -(r ^ 2) • (p : EuclideanSpace ℝ (Fin (d + 1))) := by
    have hιd : MDifferentiableAt (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) ι p :=
      (contMDiff_coe_sphere (m := 1) p).mdifferentiableAt one_ne_zero
    have hhd := (hheight p).mdifferentiableAt (by simp)
    rw [hV_amb, mvfderiv_fun_sub mdifferentiableAt_const (hhd.fun_smul hιd), mvfderiv_const,
      mvfderiv_fun_smul hhd hιd]
    simp only [zero_sub, neg_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      TauCeti.mvfderiv_inner_coe_sphere]
    have hbp : inner ℝ b (p : EuclideanSpace ℝ (Fin (d + 1))) = 0 := by
      rw [real_inner_comm]; exact TauCeti.inner_coe_mvfderiv_subtypeVal_sphere (n := d) p u
    have hbb : inner ℝ b (mvfderiv (𝓡 d) Subtype.val p u) = r ^ 2 := by
      change inner ℝ b b = r ^ 2
      rw [real_inner_self_eq_norm_sq, show ‖b‖ = r by
        rw [show b = mvfderiv (𝓡 d) ι p u from rfl, ← norm_tangentSpace_sphere]]
    rw [hbp, zero_smul, zero_add, hbb, ← neg_smul]
  let a : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) (ι p) :=
    -(r ^ 2) • sphereOutwardNormal d p
  have hamb : ambientCovDerivAlong (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) ι V p u = a := by
    have hc := continuousLinearMapAt_ambientCovDerivAlong ((hι.contMDiff.of_le (by simp)) p) hV_md u
    have hmem : ι p ∈ (trivializationAt (EuclideanSpace ℝ (Fin (d + 1)))
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)))) (ι p)).baseSet :=
      FiberBundle.mem_baseSet_trivializationAt _ _ _
    apply ((trivializationAt (EuclideanSpace ℝ (Fin (d + 1)))
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)))) (ι p)).continuousLinearEquivAt ℝ (ι p)
      hmem).injective
    rw [Bundle.Trivialization.coe_continuousLinearEquivAt_eq _ hmem, hc,
      christoffelMap_leviCivita_model_space, zero_apply, zero_apply, add_zero]
    have ha_eq : a = (NormedSpace.fromTangentSpace (ι p)).symm
        (-(r ^ 2) • (p : EuclideanSpace ℝ (Fin (d + 1)))) := by
      rw [map_smul]; rfl
    rw [ha_eq]
    exact hD.trans (by simp; rfl)
  have ha_orth : a ∈ (LinearMap.range
      (mfderiv (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) ι p).toLinearMap)ᗮ :=
    Submodule.smul_mem _ _ (sphereOutwardNormal_mem_orthogonal d p)
  rw [show manifoldSecondFundamentalForm (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) ι p u u =
        manifoldSecondFundamentalForm (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) ι p u (V p) by
      rw [hVp],
    manifoldSecondFundamentalForm_eq_of_section ((hι.contMDiff.of_le (by simp)) p) hV_md u,
    hamb, Submodule.starProjection_eq_self_iff.mpr ha_orth]

/-- **Spherical witness**: on `S^d ↪ ℝ^{d+1}` with outward unit normal, `A(u, v) = ⟪u, v⟫`. -/
theorem scalarSecondFundamentalForm_sphere (d : ℕ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (u v : TangentSpace (𝓡 d) p) :
    scalarSecondFundamentalForm (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)))
        ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 →
          EuclideanSpace ℝ (Fin (d + 1))) p (sphereOutwardNormal d p) u v =
      inner ℝ u v := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hι2 : ContMDiffAt (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) 2
      ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 →
        EuclideanSpace ℝ (Fin (d + 1))) p :=
    contMDiff_coe_sphere (m := 2) p
  have hdiag (w : TangentSpace (𝓡 d) p) :
      scalarSecondFundamentalForm (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) Subtype.val p
        (sphereOutwardNormal d p) w w = ‖w‖ ^ 2 := by
    rw [scalarSecondFundamentalForm_def, manifoldSecondFundamentalForm_sphere_diag d p w,
      real_inner_smul_left, real_inner_self_eq_norm_sq, norm_sphereOutwardNormal, one_pow,
      mul_one, neg_neg]
  have hpol : scalarSecondFundamentalForm (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) Subtype.val p
        (sphereOutwardNormal d p) (u + v) (u + v) =
      scalarSecondFundamentalForm (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) Subtype.val p
        (sphereOutwardNormal d p) u u +
      2 * scalarSecondFundamentalForm (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) Subtype.val p
        (sphereOutwardNormal d p) u v +
      scalarSecondFundamentalForm (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) Subtype.val p
        (sphereOutwardNormal d p) v v := by
    rw [scalarSecondFundamentalForm_add_left hι2, scalarSecondFundamentalForm_add_right hι2,
      scalarSecondFundamentalForm_add_right hι2, scalarSecondFundamentalForm_symm hι2 _ v u]
    ring
  rw [hdiag (u + v), hdiag u, hdiag v, norm_add_sq_real] at hpol
  linarith

/-- **Spherical witness**: `S^d ↪ ℝ^{d+1}` has scalar mean curvature `H = d`. -/
theorem scalarMeanCurvature_sphere (d : ℕ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    scalarMeanCurvature (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)))
        ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 →
          EuclideanSpace ℝ (Fin (d + 1))) p (sphereOutwardNormal d p) = (d : ℝ) := by
  rw [scalarMeanCurvature_def]
  set b := stdOrthonormalBasis ℝ (TangentSpace (𝓡 d) p)
  have hsum : ∑ i, scalarSecondFundamentalForm (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)))
      Subtype.val p (sphereOutwardNormal d p) (b i) (b i) =
      ∑ _i : Fin (Module.finrank ℝ (TangentSpace (𝓡 d) p)), (1 : ℝ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [scalarSecondFundamentalForm_sphere, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
  rw [hsum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact_mod_cast (TauCeti.finrank_tangentSpace (I := 𝓡 d) p).trans finrank_euclideanSpace_fin

/-- **Spherical witness**: `S^d ↪ ℝ^{d+1}` has squared second fundamental form norm `|A|² = d`. -/
theorem scalarSecondFundamentalFormNormSq_sphere (d : ℕ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    scalarSecondFundamentalFormNormSq (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)))
        ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 →
          EuclideanSpace ℝ (Fin (d + 1))) p (sphereOutwardNormal d p) = (d : ℝ) := by
  rw [scalarSecondFundamentalFormNormSq_def]
  set b := stdOrthonormalBasis ℝ (TangentSpace (𝓡 d) p)
  have hsum : ∑ i, ∑ j, (scalarSecondFundamentalForm (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)))
      Subtype.val p (sphereOutwardNormal d p) (b i) (b j)) ^ 2 =
      ∑ _i : Fin (Module.finrank ℝ (TangentSpace (𝓡 d) p)), (1 : ℝ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · rw [scalarSecondFundamentalForm_sphere, real_inner_self_eq_norm_sq, b.orthonormal.1 i,
        one_pow, one_pow]
    · intro j _ hji
      rw [scalarSecondFundamentalForm_sphere, b.orthonormal.2 hji.symm, zero_pow two_ne_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [hsum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact_mod_cast (TauCeti.finrank_tangentSpace (I := 𝓡 d) p).trans finrank_euclideanSpace_fin

/-- **Spherical witness**: the round unit `d`-sphere `S^d ↪ ℝ^{d+1}` is totally umbilical, so
`|Å|² = 0` for `1 ≤ d`. -/
theorem tracelessSecondFundamentalFormNormSq_sphere (d : ℕ) (hd : 1 ≤ d)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    tracelessSecondFundamentalFormNormSq (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)))
        ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 →
          EuclideanSpace ℝ (Fin (d + 1))) p (sphereOutwardNormal d p) = 0 := by
  have hd_dim : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [finrank_euclideanSpace_fin]; exact hd
  have hpyth := scalarSecondFundamentalFormNormSq_eq_traceless_add
    (I_M := 𝓡 d) (I_N := 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))))
    ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 →
      EuclideanSpace ℝ (Fin (d + 1))) p hd_dim (sphereOutwardNormal d p)
  rw [scalarSecondFundamentalFormNormSq_sphere d p, scalarMeanCurvature_sphere d p,
    finrank_euclideanSpace_fin] at hpyth
  have hd_ne : (d : ℝ) ≠ 0 := by positivity
  have hsq : (d : ℝ) ^ 2 / (d : ℝ) = (d : ℝ) := by field_simp [hd_ne]
  linarith

/-- **Concrete `S² ↪ ℝ³` traced Gauss equation witness**: at every `p ∈ S²` with outward unit
normal `ν = p`, we have `Sc_{S²} = 2`, `Sc_{ℝ³} = 0`, `Ric_{ℝ³}(ν, ν) = 0`, `H = 2`, `|A|² = 2`,
verifying `2 = 0 - 2 · 0 + 2² - 2`. -/
theorem traced_gauss_witness_sphere_two
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    (leviCivitaConnection (𝓡 2)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).scalarCurvature p = 2 ∧
      (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3))).scalarCurvature (p : EuclideanSpace ℝ (Fin 3)) = 0 ∧
      (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3))).ricciTensor (p : EuclideanSpace ℝ (Fin 3))
        (sphereOutwardNormal 2 p) (sphereOutwardNormal 2 p) = 0 ∧
      scalarMeanCurvature (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Subtype.val p
        (sphereOutwardNormal 2 p) = 2 ∧
      scalarSecondFundamentalFormNormSq (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Subtype.val p
        (sphereOutwardNormal 2 p) = 2 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hcurv : (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3))).curvatureTensor (p : EuclideanSpace ℝ (Fin 3)) = 0 :=
    curvatureTensor_leviCivitaConnection_model_space (p : EuclideanSpace ℝ (Fin 3))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [TauCeti.scalarCurvature_sphere p]; norm_num
  · exact (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3))).scalarCurvature_eq_zero_of_curvatureTensor_eq_zero _ hcurv
  · rw [(leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3))).ricciTensor_eq_zero_of_curvatureTensor_eq_zero _ hcurv]
    simp
  · simpa using scalarMeanCurvature_sphere 2 p
  · simpa using scalarSecondFundamentalFormNormSq_sphere 2 p

end ConcreteWitnesses

end TauCeti.Manifold

end
