/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Conformal
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.WarpedProd.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.WarpedProd.Scalar
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.WarpedProd

/-!
# Horizontal Laplacian, Spectral Curvature Identities, and Slice Volume Scaling on Warped Products

On a Riemannian warped product `(M × N, g_M + f^2 g_N)` (`TauCeti.Manifold.IsWarpedProduct`), this
module develops:
1. Reciprocal gradient/Laplacian rules, scaling invariance of `u⁻¹ Δu` and `u⁻² ‖∇u‖²`, and the
   1-dimensional Hessian identity `Hess f(u, v) = Δf · ⟪u, v⟫`.
2. Horizontal (base-pulled-back) gradient, Hessian, and Laplace–Beltrami formulas for
   `φ ∘ Prod.fst`, together with the reciprocal warping Laplacian `Δ(f⁻¹ ∘ Prod.fst)`.
3. Exact 1D-base horizontal Ricci, spectral Ricci, and spectral scalar curvature identities for
   `u = f⁻¹ ∘ Prod.fst`, plus the exact vertical spectral Ricci identity and `iff` equivalence
   bridging vertical spectral Ricci lower bounds to intrinsic fibre Ricci lower bounds (valid in
   arbitrary base dimension).
4. Constant conformal slice volume scaling on compact fibres (`TauCeti.WithMetric`).
5. Concrete non-vacuous horospherical hyperbolic witnesses on `ℝ ×_{exp} EuclideanSpace ℝ (Fin m)`.

## Main declarations

- `TauCeti.Manifold.mgradient_inv`, `TauCeti.Manifold.laplaceBeltrami_inv`,
  `TauCeti.Manifold.inv_mul_laplaceBeltrami_smul`,
  `TauCeti.Manifold.inv_sq_mul_norm_sq_mgradient_smul`,
  `TauCeti.Manifold.hessian_eq_laplaceBeltrami_mul_inner_of_finrank_eq_one`,
  `TauCeti.Manifold.hessian_eq_laplaceBeltrami_of_finrank_eq_one`.
- `TauCeti.Manifold.IsWarpedProduct.mgradient_comp_fst`,
  `TauCeti.Manifold.IsWarpedProduct.inner_mgradient_comp_fst`,
  `TauCeti.Manifold.IsWarpedProduct.norm_sq_mgradient_comp_fst`,
  `TauCeti.Manifold.IsWarpedProduct.norm_mgradient_comp_fst`,
  `TauCeti.Manifold.IsWarpedProduct.inv_sq_mul_norm_sq_mgradient_inv_comp_fst`,
  `TauCeti.Manifold.IsWarpedProduct.hessian_comp_fst`,
  `TauCeti.Manifold.IsWarpedProduct.laplaceBeltrami_comp_fst`,
  `TauCeti.Manifold.IsWarpedProduct.laplaceBeltrami_inv_comp_fst`.
- `TauCeti.Manifold.IsWarpedProduct.ricciTensor_horizontal_bilinear_of_finrank_eq_one`,
  `TauCeti.Manifold.IsWarpedProduct.ricciTensor_horizontal_of_finrank_eq_one`,
  `TauCeti.Manifold.IsWarpedProduct.spectralRicci_inv_horizontal_of_finrank_eq_one`,
  `TauCeti.Manifold.IsWarpedProduct.spectralRicci_inv_horizontal_eq_mgradient_of_finrank_eq_one`,
  `TauCeti.Manifold.IsWarpedProduct.spectralScalar_inv_of_finrank_eq_one`,
  `TauCeti.Manifold.IsWarpedProduct.spectralScalar_inv_eq_mgradient_of_finrank_eq_one`,
  `TauCeti.Manifold.IsWarpedProduct.spectralRicci_smul_inv_vertical`,
  `TauCeti.Manifold.IsWarpedProduct.ricciTensor_vertical_lower_bound_iff_spectralRicci`,
  `TauCeti.Manifold.IsWarpedProduct.ricciTensor_vertical_lower_bound_of_spectralRicci`,
  `TauCeti.Manifold.IsWarpedProduct.ricciTensor_vertical_lower_bound_of_spectralRicci_forall`.
- `TauCeti.WithMetric.riemannianTotalVolume_rescale_const_sq`,
  `TauCeti.WithMetric.inv_pow_mul_riemannianTotalVolume_rescale_const_sq`,
  `TauCeti.WithMetric.integral_inv_pow_rescale_const_sq`.
- `TauCeti.Manifold.horosphericalWarpedMetric`,
  `TauCeti.Manifold.horosphericalWarpedMetric_def`,
  `TauCeti.Manifold.horosphericalWarpedMetric_inner`,
  `TauCeti.Manifold.isWarpedProduct_horosphericalWarpedMetric`,
  `TauCeti.Manifold.horospherical_exp_identities`,
  `TauCeti.Manifold.horospherical_exp_fin_three`.
-/

public section

open Bundle CovariantDerivative Function Manifold MeasureTheory Set VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### 1. Reciprocal calculus, scaling invariance, and 1D Hessian identity -/

section BaseCalculus

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The gradient of `f⁻¹` at a point where `f` is differentiable and nonzero:
`∇(f⁻¹) = -(f²)⁻¹ • ∇f`. -/
theorem mgradient_inv [IsManifold I 1 M] {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) (hf₀ : f x ≠ 0) :
    mgradient I (fun y ↦ (f y)⁻¹) x = -(f x ^ 2)⁻¹ • mgradient I f x := by
  simpa only [Function.comp_def, neg_inv] using
    mgradient_comp_hasDerivAt (I := I) (g := Inv.inv) (hasDerivAt_inv hf₀) hf

/-- Scaling invariance of `u⁻¹ ^ 2 * ‖∇u‖ ^ 2` under nonzero scalar multiplication `u ↦ c • u`. -/
theorem inv_sq_mul_norm_sq_mgradient_smul [IsManifold I 1 M] {c : ℝ} (hc : c ≠ 0)
    (u : M → ℝ) (x : M) :
    ((c • u) x)⁻¹ ^ 2 * ‖mgradient I (c • u) x‖ ^ 2 =
      (u x)⁻¹ ^ 2 * ‖mgradient I u x‖ ^ 2 := by
  simp only [Pi.smul_apply, smul_eq_mul, mgradient_smul, norm_smul, Real.norm_eq_abs,
    mul_inv_rev, mul_pow, sq_abs]
  field_simp [hc]

variable [IsManifold I 2 M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- The Laplace–Beltrami operator of `f⁻¹` for a nowhere-vanishing `C²` function `f`:
`Δ(f⁻¹) = -Δf / f² + 2 ‖∇f‖² / f³`. -/
theorem laplaceBeltrami_inv {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) (hf₀ : ∀ y, f y ≠ 0)
    (x : M) :
    laplaceBeltrami I (fun y ↦ (f y)⁻¹) x =
      -laplaceBeltrami I f x / f x ^ 2 + 2 * ‖mgradient I f x‖ ^ 2 / f x ^ 3 := by
  have hx : f x ≠ 0 := hf₀ x
  have hdd : deriv (deriv (Inv.inv : ℝ → ℝ)) (f x) = 2 / f x ^ 3 := by
    have h1 : deriv (Inv.inv : ℝ → ℝ) = fun t : ℝ ↦ -(t ^ 2)⁻¹ := funext fun _ ↦ deriv_inv
    rw [h1]
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * f x) (f x) := by
      simpa [pow_one] using hasDerivAt_pow 2 (f x)
    have hinv : HasDerivAt (fun t : ℝ ↦ -(t ^ 2)⁻¹) (-(-(2 * f x) / (f x ^ 2) ^ 2)) (f x) :=
      (hpow.inv (pow_ne_zero 2 hx)).neg
    rw [hinv.deriv]
    field_simp [hx]
  have hcomp := laplaceBeltrami_comp I (h := (Inv.inv : ℝ → ℝ)) (s := {0}ᶜ)
    isOpen_compl_singleton (contDiffOn_inv ℝ) hf (fun y ↦ mem_compl_singleton_iff.mpr (hf₀ y)) x
  rw [show (fun y ↦ (f y)⁻¹) = (Inv.inv : ℝ → ℝ) ∘ f from rfl, hcomp, deriv_inv, hdd]
  field_simp [hx]

/-- Scaling invariance of `u⁻¹ * Δu` under nonzero scalar multiplication `u ↦ c • u`. -/
theorem inv_mul_laplaceBeltrami_smul {c : ℝ} (hc : c ≠ 0) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) 2 u) (x : M) :
    ((c • u) x)⁻¹ * laplaceBeltrami I (c • u) x = (u x)⁻¹ * laplaceBeltrami I u x := by
  rw [Pi.smul_apply, smul_eq_mul, mul_inv_rev, laplaceBeltrami_smul I c hu x]
  field_simp [hc]

/-- On a 1-dimensional manifold, `Hess f(u, v) = Δf · ⟪u, v⟫` (no regularity assumption needed). -/
theorem hessian_eq_laplaceBeltrami_mul_inner_of_finrank_eq_one
    (hdim : Module.finrank ℝ E = 1) (f : M → ℝ) (x : M) (u v : TangentSpace I x) :
    hessian I f x u v = laplaceBeltrami I f x * inner ℝ u v := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hcard : Module.finrank ℝ (TangentSpace I x) = 1 := by
    rw [TauCeti.finrank_tangentSpace, hdim]
  let i₀ : Fin (Module.finrank ℝ (TangentSpace I x)) := ⟨0, by omega⟩
  have huniq (i : Fin (Module.finrank ℝ (TangentSpace I x))) : i = i₀ := by ext; omega
  have hrepr (w : TangentSpace I x) : w = inner ℝ (b i₀) w • b i₀ := by
    have hs := b.sum_repr' w
    rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ absurd (huniq i) hi)
      (fun h ↦ absurd (Finset.mem_univ i₀) h)] at hs
    exact hs.symm
  have hlap : laplaceBeltrami I f x = hessian I f x (b i₀) (b i₀) := by
    rw [laplaceBeltrami_eq_sum_hessian I f x b,
      Finset.sum_eq_single i₀ (fun i _ hi ↦ absurd (huniq i) hi)
        (fun h ↦ absurd (Finset.mem_univ i₀) h)]
  conv_lhs => rw [hrepr u, hrepr v]
  conv_rhs => rw [hrepr u, hrepr v]
  simp only [hessian_smul_left, hessian_smul_right, hlap, real_inner_smul_left,
    real_inner_smul_right, b.inner_eq_one, mul_one]
  ring

/-- On a 1-dimensional manifold, `Hess f(u, u) = Δf * ‖u‖ ^ 2`. -/
theorem hessian_eq_laplaceBeltrami_of_finrank_eq_one
    (hdim : Module.finrank ℝ E = 1) (f : M → ℝ) (x : M) (u : TangentSpace I x) :
    hessian I f x u u = laplaceBeltrami I f x * ‖u‖ ^ 2 := by
  rw [hessian_eq_laplaceBeltrami_mul_inner_of_finrank_eq_one hdim, real_inner_self_eq_norm_sq]

end BaseCalculus

/-! ### 2. Horizontal gradient, Hessian, and Laplace–Beltrami on warped products -/

section WarpedCalculus

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [RiemannianBundle (fun p : M × N ↦ TangentSpace (I.prod J) p)]
  {f : M → ℝ}

section Gradient

variable [IsManifold I 1 M] [IsManifold J 1 N]

/-- The warped-product gradient of `φ ∘ Prod.fst` is horizontal and agrees with the base
gradient of `φ`. -/
theorem IsWarpedProduct.mgradient_comp_fst (h : IsWarpedProduct I J N f)
    (φ : M → ℝ) (p : M × N) :
    tangentSpaceProdEquiv p (mgradient (I.prod J) (φ ∘ Prod.fst) p) =
      (mgradient I φ p.1, 0) := by
  apply (tangentSpaceProdEquiv p).symm.injective
  rw [ContinuousLinearEquiv.symm_apply_apply]
  apply ext_inner_right ℝ
  intro v
  rw [inner_mgradient, TauCeti.mvfderiv_comp_fst_apply, h.inner_eq,
    ContinuousLinearEquiv.apply_symm_apply, inner_zero_left, mul_zero, add_zero,
    tangentSpaceProdEquiv_apply, inner_mgradient]

/-- The warped-product inner product of two horizontal gradients equals the base inner product. -/
theorem IsWarpedProduct.inner_mgradient_comp_fst (h : IsWarpedProduct I J N f)
    (φ₁ φ₂ : M → ℝ) (p : M × N) :
    inner ℝ (mgradient (I.prod J) (φ₁ ∘ Prod.fst) p)
        (mgradient (I.prod J) (φ₂ ∘ Prod.fst) p) =
      inner ℝ (mgradient I φ₁ p.1) (mgradient I φ₂ p.1) := by
  rw [h.inner_eq, h.mgradient_comp_fst, h.mgradient_comp_fst, inner_zero_left, mul_zero, add_zero]

/-- The squared warped-product gradient norm of `φ ∘ Prod.fst` equals the base squared norm. -/
theorem IsWarpedProduct.norm_sq_mgradient_comp_fst (h : IsWarpedProduct I J N f)
    (φ : M → ℝ) (p : M × N) :
    ‖mgradient (I.prod J) (φ ∘ Prod.fst) p‖ ^ 2 = ‖mgradient I φ p.1‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, h.inner_mgradient_comp_fst]

/-- The warped-product gradient norm of `φ ∘ Prod.fst` equals the base gradient norm. -/
theorem IsWarpedProduct.norm_mgradient_comp_fst (h : IsWarpedProduct I J N f)
    (φ : M → ℝ) (p : M × N) :
    ‖mgradient (I.prod J) (φ ∘ Prod.fst) p‖ = ‖mgradient I φ p.1‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h.norm_sq_mgradient_comp_fst φ p)

/-- For `u = f⁻¹ ∘ Prod.fst`, `u(p)⁻² ‖∇u(p)‖² = ‖∇f(p.1)‖² / f(p.1)²`. -/
theorem IsWarpedProduct.inv_sq_mul_norm_sq_mgradient_inv_comp_fst
    (h : IsWarpedProduct I J N f) {p : M × N}
    (hf : MDifferentiableAt I 𝓘(ℝ) f p.1) (hf₀ : f p.1 ≠ 0) :
    (((fun x ↦ (f x)⁻¹) ∘ Prod.fst) p)⁻¹ ^ 2 *
        ‖mgradient (I.prod J) ((fun x ↦ (f x)⁻¹) ∘ Prod.fst) p‖ ^ 2 =
      ‖mgradient I f p.1‖ ^ 2 / f p.1 ^ 2 := by
  rw [h.norm_sq_mgradient_comp_fst, mgradient_inv hf hf₀]
  simp only [Function.comp_apply, inv_inv, norm_smul, Real.norm_eq_abs, abs_neg, mul_pow,
    abs_inv, abs_of_nonneg (sq_nonneg (f p.1))]
  field_simp [hf₀]

end Gradient

section HessianAndLaplacian

variable [IsManifold I 2 M] [IsManifold J 2 N]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle (I.prod J) 1 (E × F)
    (fun p : M × N ↦ TangentSpace (I.prod J) p)]

/-- **Horizontal Hessian on a warped product.** For `φ` of class `C²` at `p.1` and differentiable
`f`, `Hess(φ ∘ fst)(u, v) = Hess_M φ(u₁, v₁) + f ⟪∇f, ∇φ⟫_M ⟪u₂, v₂⟫_N`. No nonvanishing
assumption on `f` is required. -/
theorem IsWarpedProduct.hessian_comp_fst (h : IsWarpedProduct I J N f)
    {φ : M → ℝ} {p : M × N} (hf : MDiffAt f p.1) (hφ : ContMDiffAt I 𝓘(ℝ) 2 φ p.1)
    (u v : TangentSpace (I.prod J) p) :
    hessian (I.prod J) (φ ∘ Prod.fst) p u v =
      hessian I φ p.1 (tangentSpaceProdEquiv p u).1 (tangentSpaceProdEquiv p v).1 +
        f p.1 * inner ℝ (mgradient I f p.1) (mgradient I φ p.1) *
          inner ℝ (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p v).2 := by
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  have hgrad_eq : mgradient (I.prod J) (φ ∘ Prod.fst) =
      prodVectorField (mgradient I φ) (0 : Π y : N, TangentSpace J y) :=
    funext fun q ↦ (tangentSpaceProdEquiv q).injective <| by
      rw [h.mgradient_comp_fst, tangentSpaceProdEquiv_prodVectorField, Pi.zero_apply]
  have hG : MDiffAt (T% (mgradient I φ)) p.1 :=
    (show ContMDiffAt I I.tangent 1 (T% (mgradient I φ)) p.1 by
      simpa only [one_add_one_eq_two] using
        contMDiffAt_mgradient (I := I) (n := 1) (by simpa only [one_add_one_eq_two] using hφ)
    ).mdifferentiableAt one_ne_zero
  rw [ModelWithCorners.hessian_eq_inner_leviCivitaConnection_mgradient, hgrad_eq, h.inner_eq,
    h.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField_zero hf hG u]
  simp only [inner_smul_left, RCLike.conj_to_real,
    ModelWithCorners.hessian_eq_inner_leviCivitaConnection_mgradient, ← inner_mgradient]
  have hdiv (a b : ℝ) : f p.1 ^ 2 * (a / f p.1 * b) = f p.1 * a * b := by
    rcases eq_or_ne (f p.1) 0 with h0 | h0
    · simp [h0]
    · field_simp [h0]
  rw [hdiv]

/-- **Horizontal Laplace–Beltrami operator on a warped product.** At a point where `f(p.1) ≠ 0`,
`Δ(φ ∘ fst) = Δ_M φ + (dim F / f) ⟪∇f, ∇φ⟫_M`. -/
theorem IsWarpedProduct.laplaceBeltrami_comp_fst (h : IsWarpedProduct I J N f)
    {φ : M → ℝ} {p : M × N} (hf : MDiffAt f p.1) (hf₀ : f p.1 ≠ 0)
    (hφ : ContMDiffAt I 𝓘(ℝ) 2 φ p.1) :
    laplaceBeltrami (I.prod J) (φ ∘ Prod.fst) p =
      laplaceBeltrami I φ p.1 +
        (Module.finrank ℝ F : ℝ) / f p.1 * inner ℝ (mgradient I f p.1) (mgradient I φ p.1) := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I p.1)
  let c := stdOrthonormalBasis ℝ (TangentSpace J p.2)
  let e := h.tangentSpaceProdLinearIsometryEquiv p hf₀
  let B := (b.prod c).map e.symm
  have hB₁ (i) : B (Sum.inl i) = (tangentSpaceProdEquiv p).symm (b i, 0) := by
    simp only [B, e, OrthonormalBasis.map_apply, OrthonormalBasis.prod_apply,
      Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply,
      IsWarpedProduct.tangentSpaceProdLinearIsometryEquiv_symm_apply, smul_zero]
  have hB₂ (j) : B (Sum.inr j) = (tangentSpaceProdEquiv p).symm (0, (f p.1)⁻¹ • c j) := by
    simp only [B, e, OrthonormalBasis.map_apply, OrthonormalBasis.prod_apply,
      Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply,
      IsWarpedProduct.tangentSpaceProdLinearIsometryEquiv_symm_apply]
  rw [laplaceBeltrami_eq_sum_hessian (I.prod J) _ p B,
    laplaceBeltrami_eq_sum_hessian I φ p.1 b, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hB₁, h.hessian_comp_fst hf hφ]
    simp only [ContinuousLinearEquiv.apply_symm_apply, inner_zero_left, mul_zero, add_zero]
  · have hterm (j : Fin (Module.finrank ℝ (TangentSpace J p.2))) :
        hessian (I.prod J) (φ ∘ Prod.fst) p (B (Sum.inr j)) (B (Sum.inr j)) =
          inner ℝ (mgradient I f p.1) (mgradient I φ p.1) / f p.1 := by
      rw [hB₂, h.hessian_comp_fst hf hφ]
      simp only [ContinuousLinearEquiv.apply_symm_apply, hessian_zero_left, zero_add,
        real_inner_smul_left, real_inner_smul_right, c.inner_eq_one, mul_one]
      field_simp [hf₀]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      TauCeti.finrank_tangentSpace, nsmul_eq_mul]
    ring

/-- **Laplace–Beltrami of the reciprocal warping function `f⁻¹ ∘ Prod.fst`** on a warped product
of fibre dimension `m = dim F`: `Δ(f⁻¹ ∘ fst) = -Δ_M f / f² - (m - 2) ‖∇f‖² / f³`. -/
theorem IsWarpedProduct.laplaceBeltrami_inv_comp_fst (h : IsWarpedProduct I J N f)
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hf₀ : ∀ x, f x ≠ 0) (p : M × N) :
    laplaceBeltrami (I.prod J) ((fun x ↦ (f x)⁻¹) ∘ Prod.fst) p =
      -laplaceBeltrami I f p.1 / f p.1 ^ 2 -
        ((Module.finrank ℝ F : ℝ) - 2) * ‖mgradient I f p.1‖ ^ 2 / f p.1 ^ 3 := by
  have hp : f p.1 ≠ 0 := hf₀ p.1
  have hinv_cmd : ContMDiffAt I 𝓘(ℝ) 2 (fun x ↦ (f x)⁻¹) p.1 := (hf p.1).inv₀ hp
  have hfd : MDiffAt f p.1 := (hf p.1).mdifferentiableAt (by simp)
  rw [h.laplaceBeltrami_comp_fst hfd hp hinv_cmd, laplaceBeltrami_inv hf hf₀ p.1,
    mgradient_inv hfd hp, real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp [hp]
  ring

end HessianAndLaplacian

end WarpedCalculus

/-! ### 3. Exact curvature and spectral identities on warped products -/

section SpectralCurvature

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
  [RiemannianBundle (fun p : M × N ↦ TangentSpace (I.prod J) p)]
  [IsContMDiffRiemannianBundle (I.prod J) ∞ (E × F)
    (fun p : M × N ↦ TangentSpace (I.prod J) p)]
  {f : M → ℝ}

/-- On a 1-dimensional base, `Ric((u, 0), (v, 0)) = -(dim F) * Δ_M f / f * ⟪u, v⟫`. -/
theorem IsWarpedProduct.ricciTensor_horizontal_bilinear_of_finrank_eq_one
    (h : IsWarpedProduct I J N f) (hdim : Module.finrank ℝ E = 1)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (p : M × N) (u v : TangentSpace I p.1) :
    (leviCivitaConnection (I.prod J) (M × N)).ricciTensor p
        ((tangentSpaceProdEquiv p).symm (u, 0))
        ((tangentSpaceProdEquiv p).symm (v, 0)) =
      -(Module.finrank ℝ F : ℝ) * laplaceBeltrami I f p.1 / f p.1 * inner ℝ u v := by
  rw [h.ricciTensor_horizontal hf p u v,
    (leviCivitaConnection I M).ricciTensor_eq_zero_of_finrank_le_one p.1 hdim.le,
    hessian_eq_laplaceBeltrami_mul_inner_of_finrank_eq_one hdim]
  simp only [LinearMap.zero_apply, zero_sub]
  ring

/-- On a 1-dimensional base, for unit `e ∈ T_{p.1} M`,
`Ric((e, 0), (e, 0)) = -(dim F) * Δ_M f / f`. -/
theorem IsWarpedProduct.ricciTensor_horizontal_of_finrank_eq_one
    (h : IsWarpedProduct I J N f) (hdim : Module.finrank ℝ E = 1)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (p : M × N) {e : TangentSpace I p.1} (he : ‖e‖ = 1) :
    (leviCivitaConnection (I.prod J) (M × N)).ricciTensor p
        ((tangentSpaceProdEquiv p).symm (e, 0))
        ((tangentSpaceProdEquiv p).symm (e, 0)) =
      -(Module.finrank ℝ F : ℝ) * laplaceBeltrami I f p.1 / f p.1 := by
  rw [h.ricciTensor_horizontal_bilinear_of_finrank_eq_one hdim hf p e e,
    real_inner_self_eq_norm_sq, he, one_pow, mul_one]

/-- **Horizontal spectral Ricci identity on a 1D-base warped product.** For `u = f⁻¹ ∘ Prod.fst`
and unit horizontal `e`, `-m u⁻¹ Δu + Ric((e, 0), (e, 0)) = m (m - 2) ‖∇f‖² / f²`. -/
theorem IsWarpedProduct.spectralRicci_inv_horizontal_of_finrank_eq_one
    (h : IsWarpedProduct I J N f) (hdim : Module.finrank ℝ E = 1)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf₀ : ∀ x, f x ≠ 0) (p : M × N)
    {e : TangentSpace I p.1} (he : ‖e‖ = 1) :
    -(Module.finrank ℝ F : ℝ) * (((fun x ↦ (f x)⁻¹) ∘ Prod.fst) p)⁻¹ *
        laplaceBeltrami (I.prod J) ((fun x ↦ (f x)⁻¹) ∘ Prod.fst) p +
      (leviCivitaConnection (I.prod J) (M × N)).ricciTensor p
        ((tangentSpaceProdEquiv p).symm (e, 0))
        ((tangentSpaceProdEquiv p).symm (e, 0)) =
      (Module.finrank ℝ F : ℝ) * ((Module.finrank ℝ F : ℝ) - 2) *
        ‖mgradient I f p.1‖ ^ 2 / f p.1 ^ 2 := by
  have hp : f p.1 ≠ 0 := hf₀ p.1
  rw [h.laplaceBeltrami_inv_comp_fst (hf.of_le (by simp)) hf₀ p,
    h.ricciTensor_horizontal_of_finrank_eq_one hdim hf p he]
  simp only [Function.comp_apply, inv_inv]
  field_simp [hp]
  ring

/-- Horizontal spectral Ricci identity expressed purely in terms of `u = f⁻¹ ∘ Prod.fst`:
`-m u⁻¹ Δu + Ric((e, 0), (e, 0)) = m (m - 2) u⁻² ‖∇u‖²`. -/
theorem IsWarpedProduct.spectralRicci_inv_horizontal_eq_mgradient_of_finrank_eq_one
    (h : IsWarpedProduct I J N f) (hdim : Module.finrank ℝ E = 1)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf₀ : ∀ x, f x ≠ 0) (p : M × N)
    {e : TangentSpace I p.1} (he : ‖e‖ = 1) :
    -(Module.finrank ℝ F : ℝ) * (((fun x ↦ (f x)⁻¹) ∘ Prod.fst) p)⁻¹ *
        laplaceBeltrami (I.prod J) ((fun x ↦ (f x)⁻¹) ∘ Prod.fst) p +
      (leviCivitaConnection (I.prod J) (M × N)).ricciTensor p
        ((tangentSpaceProdEquiv p).symm (e, 0))
        ((tangentSpaceProdEquiv p).symm (e, 0)) =
      (Module.finrank ℝ F : ℝ) * ((Module.finrank ℝ F : ℝ) - 2) *
        (((fun x ↦ (f x)⁻¹) ∘ Prod.fst) p)⁻¹ ^ 2 *
        ‖mgradient (I.prod J) ((fun x ↦ (f x)⁻¹) ∘ Prod.fst) p‖ ^ 2 := by
  have hfd : MDifferentiableAt I 𝓘(ℝ) f p.1 := (hf p.1).mdifferentiableAt (by simp)
  rw [h.spectralRicci_inv_horizontal_of_finrank_eq_one hdim hf hf₀ p he,
    mul_assoc ((Module.finrank ℝ F : ℝ) * ((Module.finrank ℝ F : ℝ) - 2)),
    h.inv_sq_mul_norm_sq_mgradient_inv_comp_fst hfd (hf₀ p.1)]
  ring

/-- **Spectral scalar curvature identity on a 1D-base warped product.** For `u = f⁻¹ ∘ Prod.fst`,
`-m u⁻¹ Δu + (1 / 2) R = R_N / (2 f²) + m (m - 3) / 2 · ‖∇f‖² / f²`. -/
theorem IsWarpedProduct.spectralScalar_inv_of_finrank_eq_one
    (h : IsWarpedProduct I J N f) (hdim : Module.finrank ℝ E = 1)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf₀ : ∀ x, f x ≠ 0) (p : M × N) :
    -(Module.finrank ℝ F : ℝ) * (((fun x ↦ (f x)⁻¹) ∘ Prod.fst) p)⁻¹ *
        laplaceBeltrami (I.prod J) ((fun x ↦ (f x)⁻¹) ∘ Prod.fst) p +
      (1 / 2 : ℝ) * (leviCivitaConnection (I.prod J) (M × N)).scalarCurvature p =
      (leviCivitaConnection J N).scalarCurvature p.2 / (2 * f p.1 ^ 2) +
        (Module.finrank ℝ F : ℝ) * ((Module.finrank ℝ F : ℝ) - 3) / 2 *
          ‖mgradient I f p.1‖ ^ 2 / f p.1 ^ 2 := by
  have hp : f p.1 ≠ 0 := hf₀ p.1
  have hscalM : (leviCivitaConnection I M).scalarCurvature p.1 = 0 :=
    (leviCivitaConnection I M).scalarCurvature_eq_zero_of_ricciTensor_eq_zero p.1
      ((leviCivitaConnection I M).ricciTensor_eq_zero_of_finrank_le_one p.1 hdim.le)
  rw [h.laplaceBeltrami_inv_comp_fst (hf.of_le (by simp)) hf₀ p, h.scalarCurvature hf p hp, hscalM]
  simp only [Function.comp_apply, inv_inv, zero_add]
  field_simp [hp]
  ring

/-- Spectral scalar curvature identity expressed in terms of `u = f⁻¹ ∘ Prod.fst`:
`-m u⁻¹ Δu + (1 / 2) R = R_N / (2 f²) + m (m - 3) / 2 · u⁻² ‖∇u‖²`. -/
theorem IsWarpedProduct.spectralScalar_inv_eq_mgradient_of_finrank_eq_one
    (h : IsWarpedProduct I J N f) (hdim : Module.finrank ℝ E = 1)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf₀ : ∀ x, f x ≠ 0) (p : M × N) :
    -(Module.finrank ℝ F : ℝ) * (((fun x ↦ (f x)⁻¹) ∘ Prod.fst) p)⁻¹ *
        laplaceBeltrami (I.prod J) ((fun x ↦ (f x)⁻¹) ∘ Prod.fst) p +
      (1 / 2 : ℝ) * (leviCivitaConnection (I.prod J) (M × N)).scalarCurvature p =
      (leviCivitaConnection J N).scalarCurvature p.2 / (2 * f p.1 ^ 2) +
        (Module.finrank ℝ F : ℝ) * ((Module.finrank ℝ F : ℝ) - 3) / 2 *
          (((fun x ↦ (f x)⁻¹) ∘ Prod.fst) p)⁻¹ ^ 2 *
          ‖mgradient (I.prod J) ((fun x ↦ (f x)⁻¹) ∘ Prod.fst) p‖ ^ 2 := by
  have hfd : MDifferentiableAt I 𝓘(ℝ) f p.1 := (hf p.1).mdifferentiableAt (by simp)
  rw [h.spectralScalar_inv_of_finrank_eq_one hdim hf hf₀ p,
    mul_assoc ((Module.finrank ℝ F : ℝ) * ((Module.finrank ℝ F : ℝ) - 3) / 2),
    h.inv_sq_mul_norm_sq_mgradient_inv_comp_fst hfd (hf₀ p.1)]
  ring

/-- **Exact vertical spectral Ricci identity** (arbitrary base dimension `dim E`). For
`u = (fun x ↦ c * (f x)⁻¹) ∘ Prod.fst` (`c ≠ 0`) and unit `v ∈ T_{p.2} N`,
`-m u⁻¹ Δu + Ric((0, f⁻¹ v), (0, f⁻¹ v)) - m (m - 2) u⁻² ‖∇u‖²` equals
`(Ric_N(v, v) - (m - 1) (‖∇f‖² - f Δ_M f)) / f²`. -/
theorem IsWarpedProduct.spectralRicci_smul_inv_vertical
    (h : IsWarpedProduct I J N f) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf₀ : ∀ x, f x ≠ 0)
    {c : ℝ} (hc : c ≠ 0) (p : M × N) {v : TangentSpace J p.2} (hv : ‖v‖ = 1) :
    -(Module.finrank ℝ F : ℝ) * (((fun x ↦ c * (f x)⁻¹) ∘ Prod.fst) p)⁻¹ *
        laplaceBeltrami (I.prod J) ((fun x ↦ c * (f x)⁻¹) ∘ Prod.fst) p +
      (leviCivitaConnection (I.prod J) (M × N)).ricciTensor p
        ((tangentSpaceProdEquiv p).symm (0, (f p.1)⁻¹ • v))
        ((tangentSpaceProdEquiv p).symm (0, (f p.1)⁻¹ • v)) -
      (Module.finrank ℝ F : ℝ) * ((Module.finrank ℝ F : ℝ) - 2) *
        (((fun x ↦ c * (f x)⁻¹) ∘ Prod.fst) p)⁻¹ ^ 2 *
        ‖mgradient (I.prod J) ((fun x ↦ c * (f x)⁻¹) ∘ Prod.fst) p‖ ^ 2 =
      ((leviCivitaConnection J N).ricciTensor p.2 v v -
        ((Module.finrank ℝ F : ℝ) - 1) *
          (‖mgradient I f p.1‖ ^ 2 - f p.1 * laplaceBeltrami I f p.1)) / f p.1 ^ 2 := by
  have hp : f p.1 ≠ 0 := hf₀ p.1
  have hfd : MDifferentiableAt I 𝓘(ℝ) f p.1 := (hf p.1).mdifferentiableAt (by simp)
  have hf2 : ContMDiff I 𝓘(ℝ) 2 (fun x ↦ (f x)⁻¹) :=
    (hf.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).inv₀ hf₀
  have hfst : ContMDiff (I.prod J) I 2 (Prod.fst : M × N → M) := contMDiff_fst
  have hu2 : ContMDiff (I.prod J) 𝓘(ℝ) 2 ((fun x ↦ (f x)⁻¹) ∘ Prod.fst) := hf2.comp hfst
  have hsmul_eq : ((fun x ↦ c * (f x)⁻¹) ∘ Prod.fst : M × N → ℝ) =
      c • ((fun x ↦ (f x)⁻¹) ∘ Prod.fst) := funext fun _ ↦ rfl
  have hric : (leviCivitaConnection (I.prod J) (M × N)).ricciTensor p
        ((tangentSpaceProdEquiv p).symm (0, (f p.1)⁻¹ • v))
        ((tangentSpaceProdEquiv p).symm (0, (f p.1)⁻¹ • v)) =
      (f p.1)⁻¹ ^ 2 * ((leviCivitaConnection J N).ricciTensor p.2 v v -
        (f p.1 * laplaceBeltrami I f p.1 +
          ((Module.finrank ℝ F : ℝ) - 1) * ‖mgradient I f p.1‖ ^ 2)) := by
    have hvec : (tangentSpaceProdEquiv (I := I) (J := J) p).symm (0, (f p.1)⁻¹ • v) =
        (f p.1)⁻¹ • (tangentSpaceProdEquiv (I := I) (J := J) p).symm (0, v) := by
      rw [← map_smul, Prod.smul_mk, smul_zero]
    simp only [hvec, map_smul, LinearMap.smul_apply, smul_eq_mul,
      h.ricciTensor_vertical hf p v v, real_inner_self_eq_norm_sq, hv, one_pow, mul_one]
    ring
  rw [hsmul_eq, mul_assoc (-(Module.finrank ℝ F : ℝ)),
    inv_mul_laplaceBeltrami_smul (I := I.prod J) hc hu2 p,
    mul_assoc ((Module.finrank ℝ F : ℝ) * ((Module.finrank ℝ F : ℝ) - 2)),
    inv_sq_mul_norm_sq_mgradient_smul (I := I.prod J) hc ((fun x ↦ (f x)⁻¹) ∘ Prod.fst) p,
    h.laplaceBeltrami_inv_comp_fst (hf.of_le (by simp)) hf₀ p,
    h.inv_sq_mul_norm_sq_mgradient_inv_comp_fst hfd hp, hric]
  simp only [Function.comp_apply, inv_inv]
  field_simp [hp]
  ring

/-- **Vertical spectral Ricci lower bound equivalence.** At unit `v ∈ T_{p.2} N` for
`u = (fun x ↦ c * (f x)⁻¹) ∘ Prod.fst` (`c ≠ 0`), the vertical spectral Ricci inequality is
equivalent to the intrinsic fibre Ricci bound `(m - 1) (‖∇f‖² - f Δ_M f) ≤ Ric_N(v, v)`. -/
theorem IsWarpedProduct.ricciTensor_vertical_lower_bound_iff_spectralRicci
    (h : IsWarpedProduct I J N f) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf₀ : ∀ x, f x ≠ 0)
    {c : ℝ} (hc : c ≠ 0) (p : M × N) {v : TangentSpace J p.2} (hv : ‖v‖ = 1) :
    (Module.finrank ℝ F : ℝ) * ((Module.finrank ℝ F : ℝ) - 2) *
        (((fun x ↦ c * (f x)⁻¹) ∘ Prod.fst) p)⁻¹ ^ 2 *
        ‖mgradient (I.prod J) ((fun x ↦ c * (f x)⁻¹) ∘ Prod.fst) p‖ ^ 2 ≤
      -(Module.finrank ℝ F : ℝ) * (((fun x ↦ c * (f x)⁻¹) ∘ Prod.fst) p)⁻¹ *
          laplaceBeltrami (I.prod J) ((fun x ↦ c * (f x)⁻¹) ∘ Prod.fst) p +
        (leviCivitaConnection (I.prod J) (M × N)).ricciTensor p
          ((tangentSpaceProdEquiv p).symm (0, (f p.1)⁻¹ • v))
          ((tangentSpaceProdEquiv p).symm (0, (f p.1)⁻¹ • v)) ↔
      ((Module.finrank ℝ F : ℝ) - 1) *
        (‖mgradient I f p.1‖ ^ 2 - f p.1 * laplaceBeltrami I f p.1) ≤
      (leviCivitaConnection J N).ricciTensor p.2 v v := by
  have hid := h.spectralRicci_smul_inv_vertical hf hf₀ hc p hv
  have hf2 : 0 < f p.1 ^ 2 := sq_pos_of_ne_zero (hf₀ p.1)
  rw [← sub_nonneg, hid, div_nonneg_iff]
  exact ⟨fun h0 ↦ sub_nonneg.mp (h0.resolve_right fun hc' ↦ by linarith).1,
    fun hle ↦ Or.inl ⟨sub_nonneg.mpr hle, hf2.le⟩⟩

/-- Forward bridge from the vertical spectral Ricci lower bound at a unit vector `v` to
`((dim F : ℝ) - 1) * (‖∇f‖² - f Δ_M f) ≤ Ric_N(v, v)`. -/
theorem IsWarpedProduct.ricciTensor_vertical_lower_bound_of_spectralRicci
    (h : IsWarpedProduct I J N f) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf₀ : ∀ x, f x ≠ 0)
    {c : ℝ} (hc : c ≠ 0) (p : M × N) {v : TangentSpace J p.2} (hv : ‖v‖ = 1)
    (hspec :
      (Module.finrank ℝ F : ℝ) * ((Module.finrank ℝ F : ℝ) - 2) *
          (((fun x ↦ c * (f x)⁻¹) ∘ Prod.fst) p)⁻¹ ^ 2 *
          ‖mgradient (I.prod J) ((fun x ↦ c * (f x)⁻¹) ∘ Prod.fst) p‖ ^ 2 ≤
        -(Module.finrank ℝ F : ℝ) * (((fun x ↦ c * (f x)⁻¹) ∘ Prod.fst) p)⁻¹ *
            laplaceBeltrami (I.prod J) ((fun x ↦ c * (f x)⁻¹) ∘ Prod.fst) p +
          (leviCivitaConnection (I.prod J) (M × N)).ricciTensor p
            ((tangentSpaceProdEquiv p).symm (0, (f p.1)⁻¹ • v))
            ((tangentSpaceProdEquiv p).symm (0, (f p.1)⁻¹ • v))) :
    ((Module.finrank ℝ F : ℝ) - 1) *
        (‖mgradient I f p.1‖ ^ 2 - f p.1 * laplaceBeltrami I f p.1) ≤
      (leviCivitaConnection J N).ricciTensor p.2 v v :=
  (h.ricciTensor_vertical_lower_bound_iff_spectralRicci hf hf₀ hc p hv).mp hspec

/-- For arbitrary tangent vectors `X ∈ T_{p.2} N`, the unit-vector spectral Ricci lower bound
implies `((dim F : ℝ) - 1) * (‖∇f‖² - f Δ_M f) * ‖X‖² ≤ Ric_N(X, X)`. -/
theorem IsWarpedProduct.ricciTensor_vertical_lower_bound_of_spectralRicci_forall
    (h : IsWarpedProduct I J N f) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf₀ : ∀ x, f x ≠ 0)
    {c : ℝ} (hc : c ≠ 0) (p : M × N)
    (hspec : ∀ v : TangentSpace J p.2, ‖v‖ = 1 →
      (Module.finrank ℝ F : ℝ) * ((Module.finrank ℝ F : ℝ) - 2) *
          (((fun x ↦ c * (f x)⁻¹) ∘ Prod.fst) p)⁻¹ ^ 2 *
          ‖mgradient (I.prod J) ((fun x ↦ c * (f x)⁻¹) ∘ Prod.fst) p‖ ^ 2 ≤
        -(Module.finrank ℝ F : ℝ) * (((fun x ↦ c * (f x)⁻¹) ∘ Prod.fst) p)⁻¹ *
            laplaceBeltrami (I.prod J) ((fun x ↦ c * (f x)⁻¹) ∘ Prod.fst) p +
          (leviCivitaConnection (I.prod J) (M × N)).ricciTensor p
            ((tangentSpaceProdEquiv p).symm (0, (f p.1)⁻¹ • v))
            ((tangentSpaceProdEquiv p).symm (0, (f p.1)⁻¹ • v)))
    (X : TangentSpace J p.2) :
    ((Module.finrank ℝ F : ℝ) - 1) *
        (‖mgradient I f p.1‖ ^ 2 - f p.1 * laplaceBeltrami I f p.1) * ‖X‖ ^ 2 ≤
      (leviCivitaConnection J N).ricciTensor p.2 X X := by
  by_cases hX : X = 0
  · subst hX; simp
  · have hnorm : ‖X‖ ≠ 0 := norm_ne_zero_iff.mpr hX
    let v : TangentSpace J p.2 := ‖X‖⁻¹ • X
    have hv : ‖v‖ = 1 := by simp [v, norm_smul, inv_mul_cancel₀ hnorm]
    have hunit := h.ricciTensor_vertical_lower_bound_of_spectralRicci hf hf₀ hc p hv (hspec v hv)
    have hXeq : X = ‖X‖ • v := by simp [v, smul_smul, mul_inv_cancel₀ hnorm]
    conv_rhs => rw [hXeq]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [show ‖X‖ * (‖X‖ * (leviCivitaConnection J N).ricciTensor p.2 v v) =
        (leviCivitaConnection J N).ricciTensor p.2 v v * ‖X‖ ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right hunit (sq_nonneg _)

end SpectralCurvature

end TauCeti.Manifold

/-! ### 4. Constant warped-slice volume scaling -/

namespace TauCeti.WithMetric

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} {n : ℕ∞ω}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N] [CompactSpace N]
  (g : ContMDiffRiemannianMetric J n F (fun y : N ↦ TangentSpace J y))

/-- **Constant warped-slice volume scaling.** Rescaling a compact Riemannian manifold `(N, g)` of
dimension `m` by the positive constant `c²` multiplies its total volume by `c ^ m`. -/
theorem riemannianTotalVolume_rescale_const_sq {c : ℝ} (hc : 0 < c)
    {hf : ContMDiff J 𝓘(ℝ) n (fun _ : N ↦ c ^ 2)} {hf_pos : ∀ _ : N, 0 < c ^ 2} :
    riemannianTotalVolume J (WithMetric (g.rescale (fun _ ↦ c ^ 2) hf hf_pos)) =
      c ^ Module.finrank ℝ F * riemannianTotalVolume J (WithMetric g) := by
  have hpow : (c ^ 2 : ℝ) ^ ((Module.finrank ℝ F : ℝ) / 2) = c ^ Module.finrank ℝ F := by
    rw [show (c ^ 2 : ℝ) = c ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hc.le]
    have h2 : (2 : ℝ) * ((Module.finrank ℝ F : ℝ) / 2) = (Module.finrank ℝ F : ℝ) := by ring
    rw [h2, Real.rpow_natCast]
  rw [riemannianTotalVolume_rescale, integral_const]
  simp only [hpow, smul_eq_mul, ← riemannianTotalVolume_def]
  ring

/-- Multiplying the total volume of `c² g` by `c⁻¹ ^ m` recovers the total volume of `g`. -/
theorem inv_pow_mul_riemannianTotalVolume_rescale_const_sq {c : ℝ} (hc : 0 < c)
    {hf : ContMDiff J 𝓘(ℝ) n (fun _ : N ↦ c ^ 2)} {hf_pos : ∀ _ : N, 0 < c ^ 2} :
    c⁻¹ ^ Module.finrank ℝ F *
        riemannianTotalVolume J (WithMetric (g.rescale (fun _ ↦ c ^ 2) hf hf_pos)) =
      riemannianTotalVolume J (WithMetric g) := by
  rw [riemannianTotalVolume_rescale_const_sq g hc, ← mul_assoc, ← mul_pow,
    inv_mul_cancel₀ hc.ne', one_pow, one_mul]

/-- Integrating the constant weight `c⁻¹ ^ m` over `(N, c² g)` recovers the total volume of
`(N, g)`. -/
theorem integral_inv_pow_rescale_const_sq {c : ℝ} (hc : 0 < c)
    {hf : ContMDiff J 𝓘(ℝ) n (fun _ : N ↦ c ^ 2)} {hf_pos : ∀ _ : N, 0 < c ^ 2} :
    ∫ _ : WithMetric (g.rescale (fun _ ↦ c ^ 2) hf hf_pos), c⁻¹ ^ Module.finrank ℝ F
        ∂riemannianVolume J (WithMetric (g.rescale (fun _ ↦ c ^ 2) hf hf_pos)) =
      riemannianTotalVolume J (WithMetric g) := by
  rw [integral_const, smul_eq_mul, ← riemannianTotalVolume_def, mul_comm,
    inv_pow_mul_riemannianTotalVolume_rescale_const_sq g hc]

end TauCeti.WithMetric

/-! ### 5. Concrete non-vacuous hyperbolic horospherical witnesses -/

namespace TauCeti.Manifold

section HyperbolicWitnesses

private theorem mgradient_exp_real (t : ℝ) :
    ‖mgradient 𝓘(ℝ, ℝ) Real.exp t‖ = Real.exp t := by
  have hgrad : gradient Real.exp t = Real.exp t := by
    rw [gradient_eq_deriv, Real.deriv_exp]
    exact conj_trivial (Real.exp t)
  rw [norm_eq_sqrt_real_inner, inner_tangentSpace_vectorSpace]
  have hg : NormedSpace.fromTangentSpace t (mgradient 𝓘(ℝ, ℝ) Real.exp t) = Real.exp t := by
    change mgradient 𝓘(ℝ, ℝ) Real.exp t = (Real.exp t : ℝ)
    rw [mgradient_eq_gradient, hgrad]
  rw [hg, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, Real.sqrt_sq (Real.exp_pos t).le]

private theorem laplaceBeltrami_exp_real (t : ℝ) :
    laplaceBeltrami 𝓘(ℝ, ℝ) Real.exp t = Real.exp t := by
  rw [laplaceBeltrami_eq_laplacian (Real.contDiff_exp (n := 2)) t]
  simp [iteratedDeriv_succ, Real.deriv_exp]

/-- Smooth warped-product horospherical metric `dt² + e^(2t) g_{ℝ^m}` on
`ℝ × EuclideanSpace ℝ (Fin m)`. -/
def horosphericalWarpedMetric (m : ℕ) :
    ContMDiffRiemannianMetric (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) ∞
      (ℝ × EuclideanSpace ℝ (Fin m))
      (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦
        TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) p) :=
  ((riemannianMetricVectorSpace ℝ).ofLE le_top).warpedProdTangentSpace
    Real.exp (Real.contDiff_exp (n := ∞)).contMDiff Real.exp_ne_zero
    ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin m))).ofLE le_top)

/-- Definition lemma for `horosphericalWarpedMetric`. -/
theorem horosphericalWarpedMetric_def (m : ℕ) :
    horosphericalWarpedMetric m =
      ((riemannianMetricVectorSpace ℝ).ofLE le_top).warpedProdTangentSpace
        Real.exp (Real.contDiff_exp (n := ∞)).contMDiff Real.exp_ne_zero
        ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin m))).ofLE le_top) := by
  rfl

/-- Inner product formula for `horosphericalWarpedMetric`. -/
@[simp]
theorem horosphericalWarpedMetric_inner (m : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin m))
    (v w : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) p) :
    (horosphericalWarpedMetric m).inner p v w =
      inner ℝ (tangentSpaceProdEquiv p v).1 (tangentSpaceProdEquiv p w).1 +
        Real.exp p.1 ^ 2 *
          inner ℝ (tangentSpaceProdEquiv p v).2 (tangentSpaceProdEquiv p w).2 := by
  rw [horosphericalWarpedMetric_def, Bundle.ContMDiffRiemannianMetric.warpedProdTangentSpace_inner,
    Bundle.ContMDiffRiemannianMetric.ofLE_inner, Bundle.ContMDiffRiemannianMetric.ofLE_inner]
  rfl

/-- `horosphericalWarpedMetric m` satisfies `IsWarpedProduct` with warping function `Real.exp`. -/
theorem isWarpedProduct_horosphericalWarpedMetric (m : ℕ) :
    let _ : RiemannianBundle (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦
        TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) p) :=
      ⟨(horosphericalWarpedMetric m).toRiemannianMetric⟩
    IsWarpedProduct 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin m)) Real.exp := by
  intro _
  exact ⟨fun p v w ↦ horosphericalWarpedMetric_inner m p v w⟩

/-- **Concrete horospherical hyperbolic witness** on
`(ℝ × EuclideanSpace ℝ (Fin m), dt² + e^{2t} g_{ℝ^m})` with `u(t, y) = e^{-t}`:
1. `Δu(t, y) = -(m - 1) e^{-t}`;
2. `-m u⁻¹ Δu + Ric((1, 0), (1, 0)) = m (m - 2)`;
3. `-m u⁻¹ Δu + (1 / 2) R = m (m - 3) / 2`. -/
theorem horospherical_exp_identities (m : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin m)) :
    let _ : RiemannianBundle (fun q : ℝ × EuclideanSpace ℝ (Fin m) ↦
        TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) q) :=
      ⟨(horosphericalWarpedMetric m).toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) ∞
        (ℝ × EuclideanSpace ℝ (Fin m))
        (fun q : ℝ × EuclideanSpace ℝ (Fin m) ↦
          TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) q) :=
      Bundle.instIsContMDiffRiemannianBundle (horosphericalWarpedMetric m)
    let u : ℝ × EuclideanSpace ℝ (Fin m) → ℝ := (fun t ↦ (Real.exp t)⁻¹) ∘ Prod.fst
    laplaceBeltrami (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) u p =
        -((m : ℝ) - 1) * (Real.exp p.1)⁻¹ ∧
      -(m : ℝ) * (u p)⁻¹ *
          laplaceBeltrami (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) u p +
        (leviCivitaConnection (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m)))
            (ℝ × EuclideanSpace ℝ (Fin m))).ricciTensor p
          ((tangentSpaceProdEquiv p).symm ((1 : TangentSpace 𝓘(ℝ, ℝ) p.1), 0))
          ((tangentSpaceProdEquiv p).symm ((1 : TangentSpace 𝓘(ℝ, ℝ) p.1), 0)) =
        (m : ℝ) * ((m : ℝ) - 2) ∧
      -(m : ℝ) * (u p)⁻¹ *
          laplaceBeltrami (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) u p +
        (1 / 2 : ℝ) *
          (leviCivitaConnection (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m)))
            (ℝ × EuclideanSpace ℝ (Fin m))).scalarCurvature p =
        (m : ℝ) * ((m : ℝ) - 3) / 2 := by
  intro _ _ u
  have hwarp : IsWarpedProduct 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin m)) Real.exp :=
    isWarpedProduct_horosphericalWarpedMetric m
  have he : Real.exp p.1 ≠ 0 := Real.exp_ne_zero p.1
  refine ⟨?_, ?_, ?_⟩
  · rw [hwarp.laplaceBeltrami_inv_comp_fst (Real.contDiff_exp (n := 2)).contMDiff
      Real.exp_ne_zero p, laplaceBeltrami_exp_real, mgradient_exp_real,
      finrank_euclideanSpace_fin]
    field_simp [he]
    ring
  · have h1 : ‖(1 : TangentSpace 𝓘(ℝ, ℝ) p.1)‖ = 1 := by
      rw [norm_eq_sqrt_real_inner, inner_tangentSpace_vectorSpace]
      change √(inner ℝ (1 : ℝ) (1 : ℝ)) = 1
      simp
    have hspec := hwarp.spectralRicci_inv_horizontal_of_finrank_eq_one (Module.finrank_self ℝ)
      (Real.contDiff_exp (n := ∞)).contMDiff Real.exp_ne_zero p h1
    rw [finrank_euclideanSpace_fin, mgradient_exp_real] at hspec
    simpa [u, div_self (pow_ne_zero 2 he)] using hspec
  · have hscalN : (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
        (EuclideanSpace ℝ (Fin m))).scalarCurvature p.2 = 0 :=
      (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
        (EuclideanSpace ℝ (Fin m))).scalarCurvature_eq_zero_of_curvatureTensor_eq_zero p.2
        (curvatureTensor_leviCivitaConnection_model_space p.2)
    have hspec := hwarp.spectralScalar_inv_of_finrank_eq_one (Module.finrank_self ℝ)
      (Real.contDiff_exp (n := ∞)).contMDiff Real.exp_ne_zero p
    rw [finrank_euclideanSpace_fin, hscalN, mgradient_exp_real] at hspec
    rw [hspec]
    field_simp [he]
    ring

/-- Explicit numeric witness at `m = 3` (`p = (0, 0)` on `ℝ × ℝ³`):
`Δ(e^{-t}) = -2`, horizontal spectral Ricci `= 3 ≠ 0`, and spectral scalar `= 0`
(the critical 4-dimensional cancellation `m = 3`). -/
theorem horospherical_exp_fin_three :
    let _ : RiemannianBundle (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦
        TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) q) :=
      ⟨(horosphericalWarpedMetric 3).toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (ℝ × EuclideanSpace ℝ (Fin 3))
        (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦
          TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) q) :=
      Bundle.instIsContMDiffRiemannianBundle (horosphericalWarpedMetric 3)
    let p : ℝ × EuclideanSpace ℝ (Fin 3) := (0, 0)
    let u : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ := (fun t ↦ (Real.exp t)⁻¹) ∘ Prod.fst
    laplaceBeltrami (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) u p = -2 ∧
      -(3 : ℝ) * (u p)⁻¹ *
          laplaceBeltrami (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) u p +
        (leviCivitaConnection (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
            (ℝ × EuclideanSpace ℝ (Fin 3))).ricciTensor p
          ((tangentSpaceProdEquiv p).symm ((1 : TangentSpace 𝓘(ℝ, ℝ) p.1), 0))
          ((tangentSpaceProdEquiv p).symm ((1 : TangentSpace 𝓘(ℝ, ℝ) p.1), 0)) = 3 ∧
      -(3 : ℝ) * (u p)⁻¹ *
          laplaceBeltrami (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) u p +
        (1 / 2 : ℝ) *
          (leviCivitaConnection (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
            (ℝ × EuclideanSpace ℝ (Fin 3))).scalarCurvature p = 0 := by
  intro _ _ p u
  obtain ⟨h1, h2, h3⟩ := horospherical_exp_identities 3 p
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]; norm_num [p, Real.exp_zero]
  · simp only [Nat.cast_ofNat] at h2
    exact h2.trans (by norm_num)
  · simp only [Nat.cast_ofNat] at h3
    exact h3.trans (by norm_num)

end HyperbolicWitnesses

end TauCeti.Manifold

end
