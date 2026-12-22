/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.PseudoRiemannian.Pseudosymmetry
public import PaperLib.Geometry.PseudoRiemannian.ContractedBianchi

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Covariant Derivatives of `(0, 4)` Tensors, Recurrent Curvature, Weak Symmetry, and Venzi Spaces

Pointwise covariant differentiation `derivFourTensor` of `(0, 4)` tensor fields on smooth tangent
bundles, the Kulkarni–Nomizu Leibniz rule, Ruse–Walker recurrence, Tamássy–Binh weak symmetry,
Chaki pseudosymmetry and pseudo-Ricci symmetry, Suh–Kwon–Pyo / Mantica–Suh recurrent `1`-forms
and curvature `2`-forms, Venzi spaces, Gray cyclic-parallel and Ferus Codazzi `(0, 2)` tensors,
metric-compatible covariant derivatives of the lowered Riemann, Weyl, concircular, conharmonic,
and projective curvature tensors, and `3`-dimensional Minkowski witnesses.

## References

- H. S. Ruse, *J. London Math. Soc.* **21** (1946), 243–247; A. G. Walker, *Proc. London Math.
  Soc. (2)* **52** (1950), 36–64.
- A. Gray, *Geom. Dedicata* **7** (1978), 259–280; D. Ferus, *LNM* **838** (1981), 257.
- P. Venzi, *Rev. Roumaine Math. Pures Appl.* **30** (1985), 295–305.
- M. C. Chaki, *An. Științ. Univ. Al. I. Cuza Iași* **33** (1987), 53–58; *Bulg. J. Phys.*
  **15** (1988), 526–531.
- L. Tamássy and T. Q. Binh, *Colloq. Math. Soc. János Bolyai* **50** (1989), 663–670.
- Y. J. Suh, J.-H. Kwon, and Y. S. Pyo, *J. Korean Math. Soc.* **40** (2003), 129–167;
  C. A. Mantica and Y. J. Suh, *Int. J. Geom. Methods Mod. Phys.* **11** (2014), 1450056.
* Absos Ali Shaikh, Faizuddin Ahmed, Biswa Ranjan Datta, *Geometrical Properties of a Point-like
  Global Monopole Spacetime*, arXiv:2301.04897 (2023) (source licensed under CC BY 4.0).
-/

public section

open Bundle CovariantDerivative FiberBundle LinearMap LinearMap.BilinForm Manifold
open scoped ContDiff Manifold Topology

noncomputable section

/-! ### 1. Pointwise Covariant Derivative `derivFourTensor` and Kulkarni–Nomizu Leibniz Rule -/

namespace CovariantDerivative

section DerivFourTensorAux

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))

/-- Directional slice `(u, v) ↦ (∇_d B)_x(u, v)` of `cov.derivBilinearTensor B x` as an algebraic
bilinear form on `TangentSpace I x`. -/
def derivBilinForm [FiniteDimensional ℝ E]
    (B : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (x : M) (d : TangentSpace I x) : LinearMap.BilinForm ℝ (TangentSpace I x) :=
  LinearMap.mk₂ ℝ (fun u v ↦ cov.derivBilinearTensor B x u v d)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
theorem derivBilinForm_def [FiniteDimensional ℝ E]
    (B : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (x : M) (d : TangentSpace I x) : cov.derivBilinForm B x d =
      LinearMap.mk₂ ℝ (fun u v ↦ cov.derivBilinearTensor B x u v d) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) := by rfl
@[simp, grind =] theorem derivBilinForm_apply [FiniteDimensional ℝ E]
    (B : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (x : M) (d u v : TangentSpace I x) :
    cov.derivBilinForm B x d u v = cov.derivBilinearTensor B x u v d := by rfl
theorem derivBilinForm_eq_zero_of_derivBilinearTensor_eq_zero [FiniteDimensional ℝ E]
    {B : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hB : cov.derivBilinearTensor B x = 0) (d : TangentSpace I x) :
    cov.derivBilinForm B x d = 0 := by ext u v; simp [hB]

private def derivFourTensorAux
    (Z : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (σ₁ σ₂ σ₃ σ₄ : Π y : M, TangentSpace I y) (x : M) (d : TangentSpace I x) : ℝ :=
  mvfderiv I (fun y ↦ Z y (σ₁ y) (σ₂ y) (σ₃ y) (σ₄ y)) x d -
    Z x (cov σ₁ x d) (σ₂ x) (σ₃ x) (σ₄ x) - Z x (σ₁ x) (cov σ₂ x d) (σ₃ x) (σ₄ x) -
    Z x (σ₁ x) (σ₂ x) (cov σ₃ x d) (σ₄ x) - Z x (σ₁ x) (σ₂ x) (σ₃ x) (cov σ₄ x d)

private lemma tensorialAt_covSlot {x : M} (d : TangentSpace I x)
    (L : (y : M) → TangentSpace I y →ₗ[ℝ] ℝ) (L₀ : TangentSpace I x →ₗ[ℝ] ℝ)
    (Φ : (Π y : M, TangentSpace I y) → ℝ)
    (hL : ∀ ⦃τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% τ) x → MDiffAt (fun y ↦ L y (τ y)) x)
    (hΦ : ∀ σ, Φ σ = mvfderiv I (fun y ↦ L y (σ y)) x d - L x (cov σ x d) - L₀ (σ x)) :
    TensorialAt I E Φ x where
  smul {f σ} hf hσ := by
    rw [hΦ, hΦ]
    have hfun : (fun y ↦ L y ((f • σ) y)) = fun y ↦ f y * L y (σ y) := funext fun y ↦ by simp
    rw [hfun, mvfderiv_fun_mul hf (hL hσ), cov.isCovariantDerivativeOnUniv.leibniz hσ hf]
    simp only [_root_.add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, Pi.smul_apply',
      map_add, map_smul, smul_eq_mul]; ring
  add {σ σ'} hσ hσ' := by
    rw [hΦ, hΦ, hΦ]
    have hfun : (fun y ↦ L y ((σ + σ') y)) = fun y ↦ L y (σ y) + L y (σ' y) :=
      funext fun y ↦ by simp
    rw [hfun, mvfderiv_fun_add (hL hσ) (hL hσ'), cov.isCovariantDerivativeOnUniv.add hσ hσ']
    simp only [_root_.add_apply, Pi.add_apply, map_add]; ring

section
variable {Z : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ} {x : M}
  (hZ : ∀ ⦃τ₁ τ₂ τ₃ τ₄ : Π y : M, TangentSpace I y⦄,
    MDiffAt (T% τ₁) x → MDiffAt (T% τ₂) x → MDiffAt (T% τ₃) x → MDiffAt (T% τ₄) x →
    MDiffAt (fun y ↦ Z y (τ₁ y) (τ₂ y) (τ₃ y) (τ₄ y)) x)

include hZ in
private lemma tensorialAt_derivFourTensorAux_first {σ₂ σ₃ σ₄ : Π y : M, TangentSpace I y}
    (h₂ : MDiffAt (T% σ₂) x) (h₃ : MDiffAt (T% σ₃) x) (h₄ : MDiffAt (T% σ₄) x)
    (d : TangentSpace I x) :
    TensorialAt I E (fun σ₁ ↦ cov.derivFourTensorAux Z σ₁ σ₂ σ₃ σ₄ x d) x :=
  cov.tensorialAt_covSlot d (fun y ↦ (((Z y).flip (σ₂ y)).flip (σ₃ y)).flip (σ₄ y))
    { toFun := fun u ↦ Z x u (cov σ₂ x d) (σ₃ x) (σ₄ x) +
        Z x u (σ₂ x) (cov σ₃ x d) (σ₄ x) + Z x u (σ₂ x) (σ₃ x) (cov σ₄ x d)
      map_add' := fun _ _ ↦ by simp only [map_add, LinearMap.add_apply]; ring
      map_smul' := fun _ _ ↦ by
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    _ (fun _ h₁ ↦ hZ h₁ h₂ h₃ h₄)
    fun _ ↦ by simp only [derivFourTensorAux, LinearMap.flip_apply, LinearMap.coe_mk,
      AddHom.coe_mk]; ring

include hZ in
private lemma tensorialAt_derivFourTensorAux_second {σ₁ σ₃ σ₄ : Π y : M, TangentSpace I y}
    (h₁ : MDiffAt (T% σ₁) x) (h₃ : MDiffAt (T% σ₃) x) (h₄ : MDiffAt (T% σ₄) x)
    (d : TangentSpace I x) :
    TensorialAt I E (fun σ₂ ↦ cov.derivFourTensorAux Z σ₁ σ₂ σ₃ σ₄ x d) x :=
  cov.tensorialAt_covSlot d (fun y ↦ ((Z y (σ₁ y)).flip (σ₃ y)).flip (σ₄ y))
    { toFun := fun u ↦ Z x (cov σ₁ x d) u (σ₃ x) (σ₄ x) +
        Z x (σ₁ x) u (cov σ₃ x d) (σ₄ x) + Z x (σ₁ x) u (σ₃ x) (cov σ₄ x d)
      map_add' := fun _ _ ↦ by simp only [map_add, LinearMap.add_apply]; ring
      map_smul' := fun _ _ ↦ by
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    _ (fun _ h₂ ↦ hZ h₁ h₂ h₃ h₄)
    fun _ ↦ by simp only [derivFourTensorAux, LinearMap.flip_apply, LinearMap.coe_mk,
      AddHom.coe_mk]; ring

include hZ in
private lemma tensorialAt_derivFourTensorAux_third {σ₁ σ₂ σ₄ : Π y : M, TangentSpace I y}
    (h₁ : MDiffAt (T% σ₁) x) (h₂ : MDiffAt (T% σ₂) x) (h₄ : MDiffAt (T% σ₄) x)
    (d : TangentSpace I x) :
    TensorialAt I E (fun σ₃ ↦ cov.derivFourTensorAux Z σ₁ σ₂ σ₃ σ₄ x d) x :=
  cov.tensorialAt_covSlot d (fun y ↦ (Z y (σ₁ y) (σ₂ y)).flip (σ₄ y))
    { toFun := fun u ↦ Z x (cov σ₁ x d) (σ₂ x) u (σ₄ x) +
        Z x (σ₁ x) (cov σ₂ x d) u (σ₄ x) + Z x (σ₁ x) (σ₂ x) u (cov σ₄ x d)
      map_add' := fun _ _ ↦ by simp only [map_add, LinearMap.add_apply]; ring
      map_smul' := fun _ _ ↦ by
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    _ (fun _ h₃ ↦ hZ h₁ h₂ h₃ h₄)
    fun _ ↦ by simp only [derivFourTensorAux, LinearMap.flip_apply, LinearMap.coe_mk,
      AddHom.coe_mk]; ring

include hZ in
private lemma tensorialAt_derivFourTensorAux_fourth {σ₁ σ₂ σ₃ : Π y : M, TangentSpace I y}
    (h₁ : MDiffAt (T% σ₁) x) (h₂ : MDiffAt (T% σ₂) x) (h₃ : MDiffAt (T% σ₃) x)
    (d : TangentSpace I x) :
    TensorialAt I E (fun σ₄ ↦ cov.derivFourTensorAux Z σ₁ σ₂ σ₃ σ₄ x d) x :=
  cov.tensorialAt_covSlot d (fun y ↦ Z y (σ₁ y) (σ₂ y) (σ₃ y))
    { toFun := fun u ↦ Z x (cov σ₁ x d) (σ₂ x) (σ₃ x) u +
        Z x (σ₁ x) (cov σ₂ x d) (σ₃ x) u + Z x (σ₁ x) (σ₂ x) (cov σ₃ x d) u
      map_add' := fun _ _ ↦ by simp only [map_add]; ring
      map_smul' := fun _ _ ↦ by simp only [map_smul, smul_eq_mul, RingHom.id_apply]; ring }
    _ (fun _ h₄ ↦ hZ h₁ h₂ h₃ h₄)
    fun _ ↦ by simp only [derivFourTensorAux, LinearMap.coe_mk, AddHom.coe_mk]; ring

include hZ in
private theorem derivFourTensorAux_congr [FiniteDimensional ℝ E]
    {σ₁ σ₁' σ₂ σ₂' σ₃ σ₃' σ₄ σ₄' : Π y : M, TangentSpace I y}
    (h₁ : MDiffAt (T% σ₁) x) (h₁' : MDiffAt (T% σ₁') x) (h₂ : MDiffAt (T% σ₂) x)
    (h₂' : MDiffAt (T% σ₂') x) (h₃ : MDiffAt (T% σ₃) x) (h₃' : MDiffAt (T% σ₃') x)
    (h₄ : MDiffAt (T% σ₄) x) (h₄' : MDiffAt (T% σ₄') x) (he₁ : σ₁ x = σ₁' x) (he₂ : σ₂ x = σ₂' x)
    (he₃ : σ₃ x = σ₃' x) (he₄ : σ₄ x = σ₄' x) (d : TangentSpace I x) :
    cov.derivFourTensorAux Z σ₁ σ₂ σ₃ σ₄ x d = cov.derivFourTensorAux Z σ₁' σ₂' σ₃' σ₄' x d :=
  ((cov.tensorialAt_derivFourTensorAux_first hZ h₂ h₃ h₄ d).pointwise h₁ h₁' he₁).trans <|
  ((cov.tensorialAt_derivFourTensorAux_second hZ h₁' h₃ h₄ d).pointwise h₂ h₂' he₂).trans <|
  ((cov.tensorialAt_derivFourTensorAux_third hZ h₁' h₂' h₄ d).pointwise h₃ h₃' he₃).trans
  ((cov.tensorialAt_derivFourTensorAux_fourth hZ h₁' h₂' h₃' d).pointwise h₄ h₄' he₄)

end
end DerivFourTensorAux

section DerivFourTensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))

private theorem tensorialAt_extend_add {Φ : (Π y : M, TangentSpace I y) → ℝ} {x : M}
    (hΦ : TensorialAt I E Φ x) (u u' : TangentSpace I x) :
    Φ (extend E (u + u')) = Φ (extend E u) + Φ (extend E u') := by
  rw [← hΦ.add (mdifferentiableAt_extend ..) (mdifferentiableAt_extend ..)]
  exact hΦ.pointwise (mdifferentiableAt_extend ..)
    (mdifferentiableAt_add_section (mdifferentiableAt_extend ..) (mdifferentiableAt_extend ..))
    (by simp)

private theorem tensorialAt_extend_smul {Φ : (Π y : M, TangentSpace I y) → ℝ} {x : M}
    (hΦ : TensorialAt I E Φ x) (c : ℝ) (u : TangentSpace I x) :
    Φ (extend E (c • u)) = c • Φ (extend E u) := by
  rw [← hΦ.smul (f := fun _ ↦ c) mdifferentiableAt_const (mdifferentiableAt_extend ..)]
  exact hΦ.pointwise (mdifferentiableAt_extend ..)
    (mdifferentiableAt_const.smul_section (mdifferentiableAt_extend ..)) (by simp)

private abbrev FourMDiffAt
    (Z : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) (x : M) : Prop :=
  ∀ ⦃τ₁ τ₂ τ₃ τ₄ : Π y : M, TangentSpace I y⦄,
    MDiffAt (T% τ₁) x → MDiffAt (T% τ₂) x → MDiffAt (T% τ₃) x → MDiffAt (T% τ₄) x →
    MDiffAt (fun y ↦ Z y (τ₁ y) (τ₂ y) (τ₃ y) (τ₄ y)) x

private def derivFourTensorMk
    {Z : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ} {x : M}
    (hZ : FourMDiffAt Z x) (d : TangentSpace I x) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  have he := fun u : TangentSpace I x ↦ mdifferentiableAt_extend I E u
  LinearMap.mk₂ ℝ
    (fun u₁ u₂ ↦ LinearMap.mk₂ ℝ
      (fun u₃ u₄ ↦ cov.derivFourTensorAux Z
        (extend E u₁) (extend E u₂) (extend E u₃) (extend E u₄) x d)
      (fun u₃ u₃' _ ↦ tensorialAt_extend_add
        (cov.tensorialAt_derivFourTensorAux_third hZ (he _) (he _) (he _) d) u₃ u₃')
      (fun c u₃ _ ↦ tensorialAt_extend_smul
        (cov.tensorialAt_derivFourTensorAux_third hZ (he _) (he _) (he _) d) c u₃)
      (fun _ u₄ u₄' ↦ tensorialAt_extend_add
        (cov.tensorialAt_derivFourTensorAux_fourth hZ (he _) (he _) (he _) d) u₄ u₄')
      (fun c _ u₄ ↦ tensorialAt_extend_smul
        (cov.tensorialAt_derivFourTensorAux_fourth hZ (he _) (he _) (he _) d) c u₄))
    (fun u₁ u₁' _ ↦ LinearMap.ext₂ fun _ _ ↦ tensorialAt_extend_add
      (cov.tensorialAt_derivFourTensorAux_first hZ (he _) (he _) (he _) d) u₁ u₁')
    (fun c u₁ _ ↦ LinearMap.ext₂ fun _ _ ↦ tensorialAt_extend_smul
      (cov.tensorialAt_derivFourTensorAux_first hZ (he _) (he _) (he _) d) c u₁)
    (fun _ u₂ u₂' ↦ LinearMap.ext₂ fun _ _ ↦ tensorialAt_extend_add
      (cov.tensorialAt_derivFourTensorAux_second hZ (he _) (he _) (he _) d) u₂ u₂')
    (fun c _ u₂ ↦ LinearMap.ext₂ fun _ _ ↦ tensorialAt_extend_smul
      (cov.tensorialAt_derivFourTensorAux_second hZ (he _) (he _) (he _) d) c u₂)

/-- The **pointwise covariant derivative `(∇_d Z)_x` of a `(0, 4)` tensor field** `Z` at `x` along
direction `d : TangentSpace I x`, determined on vector fields differentiable at `x` by
`(∇_d Z)(σ₁, σ₂, σ₃, σ₄) = d(Z(σ₁, σ₂, σ₃, σ₄)) - ∑ᵢ Z(..., ∇_d σᵢ, ...)`, and zero if `Z` does
not pair vector fields differentiable at `x` to a function differentiable at `x`. -/
def derivFourTensor
    (Z : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (x : M) (d : TangentSpace I x) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ := by
  classical exact if hZ : FourMDiffAt Z x then cov.derivFourTensorMk hZ d else 0

/-- Evaluation of `cov.derivFourTensor Z x d` on four vector fields differentiable at `x`. -/
theorem derivFourTensor_apply
    {Z : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ}
    {σ₁ σ₂ σ₃ σ₄ : Π y : M, TangentSpace I y} {x : M}
    (hZ : ∀ ⦃τ₁ τ₂ τ₃ τ₄ : Π y : M, TangentSpace I y⦄,
      MDiffAt (T% τ₁) x → MDiffAt (T% τ₂) x → MDiffAt (T% τ₃) x → MDiffAt (T% τ₄) x →
      MDiffAt (fun y ↦ Z y (τ₁ y) (τ₂ y) (τ₃ y) (τ₄ y)) x)
    (hσ₁ : MDiffAt (T% σ₁) x) (hσ₂ : MDiffAt (T% σ₂) x)
    (hσ₃ : MDiffAt (T% σ₃) x) (hσ₄ : MDiffAt (T% σ₄) x) (d : TangentSpace I x) :
    cov.derivFourTensor Z x d (σ₁ x) (σ₂ x) (σ₃ x) (σ₄ x) =
      mvfderiv I (fun y ↦ Z y (σ₁ y) (σ₂ y) (σ₃ y) (σ₄ y)) x d -
        Z x (cov σ₁ x d) (σ₂ x) (σ₃ x) (σ₄ x) - Z x (σ₁ x) (cov σ₂ x d) (σ₃ x) (σ₄ x) -
        Z x (σ₁ x) (σ₂ x) (cov σ₃ x d) (σ₄ x) - Z x (σ₁ x) (σ₂ x) (σ₃ x) (cov σ₄ x d) := by
  classical rw [derivFourTensor, dite_eq_left hZ]
  exact cov.derivFourTensorAux_congr hZ (mdifferentiableAt_extend ..) hσ₁
    (mdifferentiableAt_extend ..) hσ₂ (mdifferentiableAt_extend ..) hσ₃
    (mdifferentiableAt_extend ..) hσ₄ (by simp) (by simp) (by simp) (by simp) d

theorem derivFourTensor_eq_zero_of_not
    {Z : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ} {x : M}
    (hZ : ¬ ∀ ⦃τ₁ τ₂ τ₃ τ₄ : Π y : M, TangentSpace I y⦄,
      MDiffAt (T% τ₁) x → MDiffAt (T% τ₂) x → MDiffAt (T% τ₃) x → MDiffAt (T% τ₄) x →
      MDiffAt (fun y ↦ Z y (τ₁ y) (τ₂ y) (τ₃ y) (τ₄ y)) x)
    (d : TangentSpace I x) :
    cov.derivFourTensor Z x d = 0 := by classical simp [derivFourTensor, hZ]

theorem derivFourTensor_apply_eq_extend
    {Z : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ} {x : M}
    (hZ : ∀ ⦃τ₁ τ₂ τ₃ τ₄ : Π y : M, TangentSpace I y⦄,
      MDiffAt (T% τ₁) x → MDiffAt (T% τ₂) x → MDiffAt (T% τ₃) x → MDiffAt (T% τ₄) x →
      MDiffAt (fun y ↦ Z y (τ₁ y) (τ₂ y) (τ₃ y) (τ₄ y)) x)
    (d u₁ u₂ u₃ u₄ : TangentSpace I x) :
    cov.derivFourTensor Z x d u₁ u₂ u₃ u₄ =
      mvfderiv I (fun y ↦ Z y (extend E u₁ y) (extend E u₂ y) (extend E u₃ y) (extend E u₄ y))
          x d -
        Z x (cov (extend E u₁) x d) u₂ u₃ u₄ - Z x u₁ (cov (extend E u₂) x d) u₃ u₄ -
        Z x u₁ u₂ (cov (extend E u₃) x d) u₄ - Z x u₁ u₂ u₃ (cov (extend E u₄) x d) := by
  simpa using cov.derivFourTensor_apply hZ (mdifferentiableAt_extend I E u₁)
    (mdifferentiableAt_extend I E u₂) (mdifferentiableAt_extend I E u₃)
    (mdifferentiableAt_extend I E u₄) d

@[simp] theorem derivFourTensor_dir_zero
    (Z : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) (x : M) :
    cov.derivFourTensor Z x 0 = 0 := by
  classical by_cases hZ : FourMDiffAt Z x
  · ext; simp only [LinearMap.zero_apply, cov.derivFourTensor_apply_eq_extend hZ, map_zero,
      sub_zero]
  · exact cov.derivFourTensor_eq_zero_of_not hZ 0

theorem derivFourTensor_dir_add
    (Z : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (x : M) (d₁ d₂ : TangentSpace I x) : cov.derivFourTensor Z x (d₁ + d₂) =
      cov.derivFourTensor Z x d₁ + cov.derivFourTensor Z x d₂ := by
  classical by_cases hZ : FourMDiffAt Z x
  · ext; simp only [LinearMap.add_apply, cov.derivFourTensor_apply_eq_extend hZ, map_add]; ring
  · simp [cov.derivFourTensor_eq_zero_of_not hZ]

theorem derivFourTensor_dir_smul
    (Z : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (x : M) (c : ℝ) (d : TangentSpace I x) :
    cov.derivFourTensor Z x (c • d) = c • cov.derivFourTensor Z x d := by
  classical by_cases hZ : FourMDiffAt Z x
  · ext; simp only [LinearMap.smul_apply, cov.derivFourTensor_apply_eq_extend hZ, map_smul,
      smul_eq_mul]; ring
  · simp [cov.derivFourTensor_eq_zero_of_not hZ]

/-- The covariant derivative of the zero `(0, 4)` tensor field vanishes. -/
@[simp] theorem derivFourTensor_zero (x : M) (d : TangentSpace I x) :
    cov.derivFourTensor
      (0 : (y : M) → TangentSpace I y →ₗ[ℝ] TangentSpace I y →ₗ[ℝ]
        TangentSpace I y →ₗ[ℝ] TangentSpace I y →ₗ[ℝ] ℝ) x d = 0 := by
  ext u₁ u₂ u₃ u₄
  rw [LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply,
    cov.derivFourTensor_apply_eq_extend (Z := 0) (fun _ _ _ _ _ _ _ _ ↦ mdifferentiableAt_const)]
  simp only [Pi.zero_apply, LinearMap.zero_apply, mvfderiv_const, _root_.zero_apply, sub_self]

/-- Additivity of `derivFourTensor` on `(0, 4)` tensor fields differentiable at `x`. -/
theorem derivFourTensor_add
    {Z₁ Z₂ : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ} {x : M}
    (hZ₁ : ∀ ⦃τ₁ τ₂ τ₃ τ₄ : Π y : M, TangentSpace I y⦄,
      MDiffAt (T% τ₁) x → MDiffAt (T% τ₂) x → MDiffAt (T% τ₃) x → MDiffAt (T% τ₄) x →
      MDiffAt (fun y ↦ Z₁ y (τ₁ y) (τ₂ y) (τ₃ y) (τ₄ y)) x)
    (hZ₂ : ∀ ⦃τ₁ τ₂ τ₃ τ₄ : Π y : M, TangentSpace I y⦄,
      MDiffAt (T% τ₁) x → MDiffAt (T% τ₂) x → MDiffAt (T% τ₃) x → MDiffAt (T% τ₄) x →
      MDiffAt (fun y ↦ Z₂ y (τ₁ y) (τ₂ y) (τ₃ y) (τ₄ y)) x)
    (d : TangentSpace I x) : cov.derivFourTensor (fun y ↦ Z₁ y + Z₂ y) x d =
      cov.derivFourTensor Z₁ x d + cov.derivFourTensor Z₂ x d := by
  have hsum : FourMDiffAt (I := I) (fun y ↦ Z₁ y + Z₂ y) x :=
    fun _ _ _ _ h₁ h₂ h₃ h₄ ↦ (hZ₁ h₁ h₂ h₃ h₄).add (hZ₂ h₁ h₂ h₃ h₄)
  have he := fun u : TangentSpace I x ↦ mdifferentiableAt_extend I E u
  ext u₁ u₂ u₃ u₄
  simp only [LinearMap.add_apply, cov.derivFourTensor_apply_eq_extend hsum,
    cov.derivFourTensor_apply_eq_extend hZ₁, cov.derivFourTensor_apply_eq_extend hZ₂]
  have hd := mvfderiv_add (hZ₁ (he u₁) (he u₂) (he u₃) (he u₄))
    (hZ₂ (he u₁) (he u₂) (he u₃) (he u₄))
  rw [show (fun y ↦ Z₁ y (extend E u₁ y) (extend E u₂ y) (extend E u₃ y) (extend E u₄ y) +
      Z₂ y (extend E u₁ y) (extend E u₂ y) (extend E u₃ y) (extend E u₄ y)) =
      (fun y ↦ Z₁ y (extend E u₁ y) (extend E u₂ y) (extend E u₃ y) (extend E u₄ y)) +
        fun y ↦ Z₂ y (extend E u₁ y) (extend E u₂ y) (extend E u₃ y) (extend E u₄ y) from rfl,
    hd]; simp only [_root_.add_apply]; ring

/-- **Scalar-function Leibniz rule for `derivFourTensor`**:
`∇_d(f • Z) = df(d) • Z + f • ∇_d Z`. -/
theorem derivFourTensor_smul_fun {f : M → ℝ}
    {Z : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ} {x : M}
    (hf : MDiffAt f x)
    (hZ : ∀ ⦃τ₁ τ₂ τ₃ τ₄ : Π y : M, TangentSpace I y⦄,
      MDiffAt (T% τ₁) x → MDiffAt (T% τ₂) x → MDiffAt (T% τ₃) x → MDiffAt (T% τ₄) x →
      MDiffAt (fun y ↦ Z y (τ₁ y) (τ₂ y) (τ₃ y) (τ₄ y)) x)
    (d : TangentSpace I x) : cov.derivFourTensor (fun y ↦ f y • Z y) x d =
      mvfderiv I f x d • Z x + f x • cov.derivFourTensor Z x d := by
  have hfZ : FourMDiffAt (I := I) (fun y ↦ f y • Z y) x :=
    fun _ _ _ _ h₁ h₂ h₃ h₄ ↦ hf.mul (hZ h₁ h₂ h₃ h₄)
  have he := fun u : TangentSpace I x ↦ mdifferentiableAt_extend I E u
  ext u₁ u₂ u₃ u₄
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    cov.derivFourTensor_apply_eq_extend hfZ, cov.derivFourTensor_apply_eq_extend hZ]
  have hd := mvfderiv_fun_mul hf (hZ (he u₁) (he u₂) (he u₃) (he u₄))
  rw [hd]; simp only [_root_.add_apply, smul_apply, extend_apply_self, smul_eq_mul]; ring

/-- Constant-scalar linearity of `derivFourTensor` on a `(0, 4)` tensor field differentiable at `x`.
-/
theorem derivFourTensor_smul_const (c : ℝ)
    {Z : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ} {x : M}
    (hZ : ∀ ⦃τ₁ τ₂ τ₃ τ₄ : Π y : M, TangentSpace I y⦄,
      MDiffAt (T% τ₁) x → MDiffAt (T% τ₂) x → MDiffAt (T% τ₃) x → MDiffAt (T% τ₄) x →
      MDiffAt (fun y ↦ Z y (τ₁ y) (τ₂ y) (τ₃ y) (τ₄ y)) x)
    (d : TangentSpace I x) :
    cov.derivFourTensor (fun y ↦ c • Z y) x d = c • cov.derivFourTensor Z x d := by
  simpa [mvfderiv_const] using cov.derivFourTensor_smul_fun (f := fun _ ↦ c) mdifferentiableAt_const
    hZ d

/-- Subtraction rule for `derivFourTensor` on `(0, 4)` tensor fields differentiable at `x`. -/
theorem derivFourTensor_sub
    {Z₁ Z₂ : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ} {x : M}
    (hZ₁ : ∀ ⦃τ₁ τ₂ τ₃ τ₄ : Π y : M, TangentSpace I y⦄,
      MDiffAt (T% τ₁) x → MDiffAt (T% τ₂) x → MDiffAt (T% τ₃) x → MDiffAt (T% τ₄) x →
      MDiffAt (fun y ↦ Z₁ y (τ₁ y) (τ₂ y) (τ₃ y) (τ₄ y)) x)
    (hZ₂ : ∀ ⦃τ₁ τ₂ τ₃ τ₄ : Π y : M, TangentSpace I y⦄,
      MDiffAt (T% τ₁) x → MDiffAt (T% τ₂) x → MDiffAt (T% τ₃) x → MDiffAt (T% τ₄) x →
      MDiffAt (fun y ↦ Z₂ y (τ₁ y) (τ₂ y) (τ₃ y) (τ₄ y)) x)
    (d : TangentSpace I x) : cov.derivFourTensor (fun y ↦ Z₁ y - Z₂ y) x d =
      cov.derivFourTensor Z₁ x d - cov.derivFourTensor Z₂ x d := by
  have hsub : (fun y ↦ Z₁ y - Z₂ y) = fun y ↦ Z₁ y + (-1 : ℝ) • Z₂ y :=
    funext fun y ↦ by ext; simp [sub_eq_add_neg]
  have hm : FourMDiffAt (I := I) (fun y ↦ (-1 : ℝ) • Z₂ y) x :=
    fun _ _ _ _ h₁ h₂ h₃ h₄ ↦ mdifferentiableAt_const.mul (hZ₂ h₁ h₂ h₃ h₄)
  rw [hsub, cov.derivFourTensor_add hZ₁ hm d, cov.derivFourTensor_smul_const (-1) hZ₂ d]
  ext; simp [sub_eq_add_neg]

omit [FiniteDimensional ℝ E] in
private lemma mdifferentiableAt_kulkarniNomizu_apply
    {B₁ B₂ : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)} {x : M}
    (hB₁ : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄,
      MDiffAt (T% σ) x → MDiffAt (T% τ) x → MDiffAt (fun y ↦ B₁ y (σ y) (τ y)) x)
    (hB₂ : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄,
      MDiffAt (T% σ) x → MDiffAt (T% τ) x → MDiffAt (fun y ↦ B₂ y (σ y) (τ y)) x) :
    FourMDiffAt (I := I) (fun y ↦ kulkarniNomizu (B₁ y) (B₂ y)) x := by
  intro _ _ _ _ h₁ h₂ h₃ h₄; simp only [kulkarniNomizu_apply]
  exact ((((hB₁ h₁ h₄).mul (hB₂ h₂ h₃)).add ((hB₁ h₂ h₃).mul (hB₂ h₁ h₄))).sub
    ((hB₁ h₁ h₃).mul (hB₂ h₂ h₄))).sub ((hB₁ h₂ h₄).mul (hB₂ h₁ h₃))

/-- **Kulkarni–Nomizu Leibniz rule for `derivFourTensor`**:
`∇_d(B₁ ⊙ B₂) = (∇_d B₁) ⊙ B₂ + B₁ ⊙ (∇_d B₂)`. -/
theorem derivFourTensor_kulkarniNomizu
    {B₁ B₂ : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)} {x : M}
    (hB₁ : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄,
      MDiffAt (T% σ) x → MDiffAt (T% τ) x → MDiffAt (fun y ↦ B₁ y (σ y) (τ y)) x)
    (hB₂ : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄,
      MDiffAt (T% σ) x → MDiffAt (T% τ) x → MDiffAt (fun y ↦ B₂ y (σ y) (τ y)) x)
    (d : TangentSpace I x) :
    cov.derivFourTensor (fun y ↦ kulkarniNomizu (B₁ y) (B₂ y)) x d =
      kulkarniNomizu (cov.derivBilinForm (fun y ↦ (B₁ y).toContinuousBilinearMap) x d) (B₂ x) +
        kulkarniNomizu (B₁ x)
          (cov.derivBilinForm (fun y ↦ (B₂ y).toContinuousBilinearMap) x d) := by
  have hev (B : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x))
      (hB : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄,
        MDiffAt (T% σ) x → MDiffAt (T% τ) x → MDiffAt (fun y ↦ B y (σ y) (τ y)) x) a b :=
    cov.derivBilinearTensor_apply_eq_extend (b := fun y ↦ (B y).toContinuousBilinearMap)
      (fun _ _ h₁ h₂ ↦ hB h₁ h₂) a b d
  ext u₁ u₂ u₃ u₄
  have hm₁ := mdifferentiableAt_extend I E u₁; have hm₂ := mdifferentiableAt_extend I E u₂
  have hm₃ := mdifferentiableAt_extend I E u₃; have hm₄ := mdifferentiableAt_extend I E u₄
  rw [cov.derivFourTensor_apply_eq_extend (mdifferentiableAt_kulkarniNomizu_apply hB₁ hB₂)
    d u₁ u₂ u₃ u₄]
  simp only [LinearMap.add_apply, kulkarniNomizu_apply, derivBilinForm_apply, hev _ hB₁, hev _ hB₂,
    LinearMap.toContinuousBilinearMap_apply]
  have hd := mvfderiv_sub
    (((hB₁ hm₁ hm₄).mul (hB₂ hm₂ hm₃)).add ((hB₁ hm₂ hm₃).mul (hB₂ hm₁ hm₄)) |>.sub
      ((hB₁ hm₁ hm₃).mul (hB₂ hm₂ hm₄))) ((hB₁ hm₂ hm₄).mul (hB₂ hm₁ hm₃))
  rw [mvfderiv_sub (((hB₁ hm₁ hm₄).mul (hB₂ hm₂ hm₃)).add ((hB₁ hm₂ hm₃).mul (hB₂ hm₁ hm₄)))
      ((hB₁ hm₁ hm₃).mul (hB₂ hm₂ hm₄)),
    mvfderiv_add ((hB₁ hm₁ hm₄).mul (hB₂ hm₂ hm₃)) ((hB₁ hm₂ hm₃).mul (hB₂ hm₁ hm₄)),
    mvfderiv_mul (hB₁ hm₁ hm₄) (hB₂ hm₂ hm₃), mvfderiv_mul (hB₁ hm₂ hm₃) (hB₂ hm₁ hm₄),
    mvfderiv_mul (hB₁ hm₁ hm₃) (hB₂ hm₂ hm₄), mvfderiv_mul (hB₁ hm₂ hm₄) (hB₂ hm₁ hm₃)] at hd
  rw [show (fun y ↦ B₁ y (extend E u₁ y) (extend E u₄ y) * B₂ y (extend E u₂ y) (extend E u₃ y) +
        B₁ y (extend E u₂ y) (extend E u₃ y) * B₂ y (extend E u₁ y) (extend E u₄ y) -
        B₁ y (extend E u₁ y) (extend E u₃ y) * B₂ y (extend E u₂ y) (extend E u₄ y) -
        B₁ y (extend E u₂ y) (extend E u₄ y) * B₂ y (extend E u₁ y) (extend E u₃ y)) =
      (((fun y ↦ B₁ y (extend E u₁ y) (extend E u₄ y)) *
        (fun y ↦ B₂ y (extend E u₂ y) (extend E u₃ y))) +
        ((fun y ↦ B₁ y (extend E u₂ y) (extend E u₃ y)) *
          (fun y ↦ B₂ y (extend E u₁ y) (extend E u₄ y)))) -
        ((fun y ↦ B₁ y (extend E u₁ y) (extend E u₃ y)) *
          (fun y ↦ B₂ y (extend E u₂ y) (extend E u₄ y))) -
        ((fun y ↦ B₁ y (extend E u₂ y) (extend E u₄ y)) *
          (fun y ↦ B₂ y (extend E u₁ y) (extend E u₃ y))) from rfl,
    hd]
  simp only [_root_.sub_apply, _root_.add_apply, smul_apply, extend_apply_self, smul_eq_mul]; ring

/-- Continuous-bilinear-map specialization of `derivFourTensor_kulkarniNomizu`. -/
theorem derivFourTensor_kulkarniNomizu_clm
    {B₁ B₂ : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hB₁ : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄,
      MDiffAt (T% σ) x → MDiffAt (T% τ) x → MDiffAt (fun y ↦ B₁ y (σ y) (τ y)) x)
    (hB₂ : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄,
      MDiffAt (T% σ) x → MDiffAt (T% τ) x → MDiffAt (fun y ↦ B₂ y (σ y) (τ y)) x)
    (d : TangentSpace I x) :
    cov.derivFourTensor (fun y ↦ kulkarniNomizu (B₁ y).toBilinForm (B₂ y).toBilinForm) x d =
      kulkarniNomizu (cov.derivBilinForm B₁ x d) (B₂ x).toBilinForm +
        kulkarniNomizu (B₁ x).toBilinForm (cov.derivBilinForm B₂ x d) := by
  have heq (B : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
      cov.derivBilinForm (fun y ↦ (B y).toBilinForm.toContinuousBilinearMap) x d =
        cov.derivBilinForm B x d := by ext u v; rfl
  simpa [heq] using cov.derivFourTensor_kulkarniNomizu
    (B₁ := fun y ↦ (B₁ y).toBilinForm) (B₂ := fun y ↦ (B₂ y).toBilinForm) hB₁ hB₂ d

end DerivFourTensor

/-! ### 2. Recurrence, Weak Symmetry, Chaki Pseudosymmetry, Recurrent Forms, and Codazzi Tensors -/

section Predicates02

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  (B : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)

/-- A `(0, 2)` tensor field `B` is **Ruse–Walker recurrent** with `1`-form `σ` if
`(∇_d B)(u, v) = σ(d) B(u, v)` everywhere on `M`. -/
def IsRecurrent02With (σ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ) : Prop :=
  ∀ (x : M) (d u v : TangentSpace I x), cov.derivBilinearTensor B x u v d = σ x d * B x u v
theorem isRecurrent02With_def (σ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ) :
    cov.IsRecurrent02With B σ ↔ ∀ (x : M) (d u v : TangentSpace I x),
      cov.derivBilinearTensor B x u v d = σ x d * B x u v := by rfl
@[simp, grind =] theorem isRecurrent02With_iff (σ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ) :
    cov.IsRecurrent02With B σ ↔ ∀ (x : M) (d u v : TangentSpace I x),
      cov.derivBilinearTensor B x u v d = σ x d * B x u v := by rfl

/-- A `(0, 2)` tensor field `B` is **Ruse–Walker recurrent** if `cov.IsRecurrent02With B σ` holds
for some `1`-form `σ`. -/
def IsRecurrent02 : Prop :=
  ∃ σ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ, cov.IsRecurrent02With B σ
theorem isRecurrent02_def : cov.IsRecurrent02 B ↔
    ∃ σ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ, cov.IsRecurrent02With B σ := by rfl
@[simp, grind =] theorem isRecurrent02_iff : cov.IsRecurrent02 B ↔
    ∃ σ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ, cov.IsRecurrent02With B σ := by rfl

/-- A `(0, 2)` tensor field `B` has **recurrent associated `1`-forms** (Suh–Kwon–Pyo / Mantica–Suh)
with `1`-form `σ` if `(∇_{u₁} B)(u₂, w) - (∇_{u₂} B)(u₁, w) = σ(u₁) B(u₂, w) - σ(u₂) B(u₁, w)`. -/
def IsRecurrentOneForm02With (σ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ) : Prop :=
  ∀ (x : M) (u₁ u₂ w : TangentSpace I x),
    cov.derivBilinearTensor B x u₂ w u₁ - cov.derivBilinearTensor B x u₁ w u₂ =
      σ x u₁ * B x u₂ w - σ x u₂ * B x u₁ w
theorem isRecurrentOneForm02With_def (σ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ) :
    cov.IsRecurrentOneForm02With B σ ↔ ∀ (x : M) (u₁ u₂ w : TangentSpace I x),
      cov.derivBilinearTensor B x u₂ w u₁ - cov.derivBilinearTensor B x u₁ w u₂ =
        σ x u₁ * B x u₂ w - σ x u₂ * B x u₁ w := by rfl
@[simp, grind =] theorem isRecurrentOneForm02With_iff (σ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ) :
    cov.IsRecurrentOneForm02With B σ ↔ ∀ (x : M) (u₁ u₂ w : TangentSpace I x),
      cov.derivBilinearTensor B x u₂ w u₁ - cov.derivBilinearTensor B x u₁ w u₂ =
        σ x u₁ * B x u₂ w - σ x u₂ * B x u₁ w := by rfl

/-- A `(0, 2)` tensor field `B` has **recurrent associated `1`-forms** if
`cov.IsRecurrentOneForm02With B σ` holds for some `1`-form `σ`. -/
def IsRecurrentOneForm02 : Prop :=
  ∃ σ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ, cov.IsRecurrentOneForm02With B σ
theorem isRecurrentOneForm02_def : cov.IsRecurrentOneForm02 B ↔
    ∃ σ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ, cov.IsRecurrentOneForm02With B σ := by rfl
@[simp, grind =] theorem isRecurrentOneForm02_iff : cov.IsRecurrentOneForm02 B ↔
    ∃ σ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ, cov.IsRecurrentOneForm02With B σ := by rfl

/-- A `(0, 2)` tensor field `B` is **Gray cyclic-parallel** (1978) if
`(∇_{u₁} B)(u₂, u₃) + (∇_{u₂} B)(u₃, u₁) + (∇_{u₃} B)(u₁, u₂) = 0` everywhere on `M`. -/
def IsCyclicParallel02 : Prop := ∀ (x : M) (u₁ u₂ u₃ : TangentSpace I x),
  cov.derivBilinearTensor B x u₂ u₃ u₁ + cov.derivBilinearTensor B x u₃ u₁ u₂ +
    cov.derivBilinearTensor B x u₁ u₂ u₃ = 0
theorem isCyclicParallel02_def : cov.IsCyclicParallel02 B ↔
    ∀ (x : M) (u₁ u₂ u₃ : TangentSpace I x), cov.derivBilinearTensor B x u₂ u₃ u₁ +
      cov.derivBilinearTensor B x u₃ u₁ u₂ + cov.derivBilinearTensor B x u₁ u₂ u₃ = 0 := by rfl
@[simp, grind =] theorem isCyclicParallel02_iff : cov.IsCyclicParallel02 B ↔
    ∀ (x : M) (u₁ u₂ u₃ : TangentSpace I x), cov.derivBilinearTensor B x u₂ u₃ u₁ +
      cov.derivBilinearTensor B x u₃ u₁ u₂ + cov.derivBilinearTensor B x u₁ u₂ u₃ = 0 := by rfl

/-- A `(0, 2)` tensor field `B` is a **Codazzi tensor** (Ferus 1981) if
`(∇_{u₁} B)(u₂, u₃) = (∇_{u₂} B)(u₁, u₃)` everywhere on `M`. -/
def IsCodazziTensor02 : Prop := ∀ (x : M) (u₁ u₂ u₃ : TangentSpace I x),
  cov.derivBilinearTensor B x u₂ u₃ u₁ = cov.derivBilinearTensor B x u₁ u₃ u₂
theorem isCodazziTensor02_def : cov.IsCodazziTensor02 B ↔ ∀ (x : M) (u₁ u₂ u₃ : TangentSpace I x),
    cov.derivBilinearTensor B x u₂ u₃ u₁ = cov.derivBilinearTensor B x u₁ u₃ u₂ := by rfl
@[simp, grind =] theorem isCodazziTensor02_iff : cov.IsCodazziTensor02 B ↔
    ∀ (x : M) (u₁ u₂ u₃ : TangentSpace I x),
      cov.derivBilinearTensor B x u₂ u₃ u₁ = cov.derivBilinearTensor B x u₁ u₃ u₂ := by rfl
end Predicates02

section Predicates04

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  (Z : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)

/-- A `(0, 4)` tensor field `Z` is **Ruse–Walker recurrent** with `1`-form `σ` if
`∇_d Z = σ(d) • Z` everywhere on `M`. -/
def IsRecurrent04With (σ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ) : Prop :=
  ∀ (x : M) (d : TangentSpace I x), cov.derivFourTensor Z x d = σ x d • Z x
theorem isRecurrent04With_def (σ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ) :
    cov.IsRecurrent04With Z σ ↔
      ∀ (x : M) (d : TangentSpace I x), cov.derivFourTensor Z x d = σ x d • Z x := by rfl
@[simp, grind =] theorem isRecurrent04With_iff (σ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ) :
    cov.IsRecurrent04With Z σ ↔
      ∀ (x : M) (d : TangentSpace I x), cov.derivFourTensor Z x d = σ x d • Z x := by rfl
theorem isRecurrent04With_iff_apply (σ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ) :
    cov.IsRecurrent04With Z σ ↔ ∀ (x : M) (d u₁ u₂ u₃ u₄ : TangentSpace I x),
      cov.derivFourTensor Z x d u₁ u₂ u₃ u₄ = σ x d * Z x u₁ u₂ u₃ u₄ :=
  ⟨fun h x d u₁ u₂ u₃ u₄ ↦ by simp [h x d], fun h x d ↦ by ext; exact h x d _ _ _ _⟩

/-- A `(0, 4)` tensor field `Z` is **Ruse–Walker recurrent** if `cov.IsRecurrent04With Z σ` holds
for some `1`-form `σ`. -/
def IsRecurrent04 : Prop := ∃ σ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ, cov.IsRecurrent04With Z σ
theorem isRecurrent04_def : cov.IsRecurrent04 Z ↔
    ∃ σ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ, cov.IsRecurrent04With Z σ := by rfl
@[simp, grind =] theorem isRecurrent04_iff : cov.IsRecurrent04 Z ↔
    ∃ σ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ, cov.IsRecurrent04With Z σ := by rfl

/-- A `(0, 4)` tensor field `Z` is **Tamássy–Binh weakly symmetric** (1989) with associated
`1`-forms `(P, Φ, Ψ)` if
`(∇_d Z)(u₁, u₂, u₃, u₄) = P(d) Z(u₁, u₂, u₃, u₄) + Φ(u₄) Z(u₁, u₂, u₃, d) +
  Φ(u₃) Z(u₁, u₂, d, u₄) + Ψ(u₂) Z(u₁, d, u₃, u₄) + Ψ(u₁) Z(d, u₂, u₃, u₄)`. -/
def IsWeaklySymmetric04With (P Φ Ψ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ) : Prop :=
  ∀ (x : M) (d u₁ u₂ u₃ u₄ : TangentSpace I x), cov.derivFourTensor Z x d u₁ u₂ u₃ u₄ =
    P x d * Z x u₁ u₂ u₃ u₄ + Φ x u₄ * Z x u₁ u₂ u₃ d + Φ x u₃ * Z x u₁ u₂ d u₄ +
      Ψ x u₂ * Z x u₁ d u₃ u₄ + Ψ x u₁ * Z x d u₂ u₃ u₄
theorem isWeaklySymmetric04With_def (P Φ Ψ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ) :
    cov.IsWeaklySymmetric04With Z P Φ Ψ ↔ ∀ (x : M) (d u₁ u₂ u₃ u₄ : TangentSpace I x),
      cov.derivFourTensor Z x d u₁ u₂ u₃ u₄ = P x d * Z x u₁ u₂ u₃ u₄ +
        Φ x u₄ * Z x u₁ u₂ u₃ d + Φ x u₃ * Z x u₁ u₂ d u₄ + Ψ x u₂ * Z x u₁ d u₃ u₄ +
        Ψ x u₁ * Z x d u₂ u₃ u₄ := by rfl
@[simp, grind =] theorem isWeaklySymmetric04With_iff (P Φ Ψ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ) :
    cov.IsWeaklySymmetric04With Z P Φ Ψ ↔ ∀ (x : M) (d u₁ u₂ u₃ u₄ : TangentSpace I x),
      cov.derivFourTensor Z x d u₁ u₂ u₃ u₄ = P x d * Z x u₁ u₂ u₃ u₄ +
        Φ x u₄ * Z x u₁ u₂ u₃ d + Φ x u₃ * Z x u₁ u₂ d u₄ + Ψ x u₂ * Z x u₁ d u₃ u₄ +
        Ψ x u₁ * Z x d u₂ u₃ u₄ := by rfl

/-- A `(0, 4)` tensor field `Z` is **Tamássy–Binh weakly symmetric** if
`cov.IsWeaklySymmetric04With Z P Φ Ψ` holds for some `1`-forms `P, Φ, Ψ`. -/
def IsWeaklySymmetric04 : Prop :=
  ∃ P Φ Ψ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ, cov.IsWeaklySymmetric04With Z P Φ Ψ
theorem isWeaklySymmetric04_def : cov.IsWeaklySymmetric04 Z ↔
    ∃ P Φ Ψ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ, cov.IsWeaklySymmetric04With Z P Φ Ψ := by rfl
@[simp, grind =] theorem isWeaklySymmetric04_iff : cov.IsWeaklySymmetric04 Z ↔
    ∃ P Φ Ψ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ, cov.IsWeaklySymmetric04With Z P Φ Ψ := by rfl

/-- A `(0, 4)` tensor field `Z` is **Chaki pseudosymmetric** (1987) with `1`-form `Φ` if
`(∇_d Z)(u₁, u₂, u₃, u₄) = 2 Φ(d) Z(u₁, u₂, u₃, u₄) + Φ(u₁) Z(d, u₂, u₃, u₄) +
  Φ(u₂) Z(u₁, d, u₃, u₄) + Φ(u₃) Z(u₁, u₂, d, u₄) + Φ(u₄) Z(u₁, u₂, u₃, d)`. -/
def IsChakiPseudosymmetric04With (Φ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ) : Prop :=
  ∀ (x : M) (d u₁ u₂ u₃ u₄ : TangentSpace I x), cov.derivFourTensor Z x d u₁ u₂ u₃ u₄ =
    2 * Φ x d * Z x u₁ u₂ u₃ u₄ + Φ x u₁ * Z x d u₂ u₃ u₄ + Φ x u₂ * Z x u₁ d u₃ u₄ +
      Φ x u₃ * Z x u₁ u₂ d u₄ + Φ x u₄ * Z x u₁ u₂ u₃ d
theorem isChakiPseudosymmetric04With_def (Φ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ) :
    cov.IsChakiPseudosymmetric04With Z Φ ↔ ∀ (x : M) (d u₁ u₂ u₃ u₄ : TangentSpace I x),
      cov.derivFourTensor Z x d u₁ u₂ u₃ u₄ = 2 * Φ x d * Z x u₁ u₂ u₃ u₄ +
        Φ x u₁ * Z x d u₂ u₃ u₄ + Φ x u₂ * Z x u₁ d u₃ u₄ + Φ x u₃ * Z x u₁ u₂ d u₄ +
        Φ x u₄ * Z x u₁ u₂ u₃ d := by rfl
@[simp, grind =] theorem isChakiPseudosymmetric04With_iff
    (Φ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ) :
    cov.IsChakiPseudosymmetric04With Z Φ ↔ ∀ (x : M) (d u₁ u₂ u₃ u₄ : TangentSpace I x),
      cov.derivFourTensor Z x d u₁ u₂ u₃ u₄ = 2 * Φ x d * Z x u₁ u₂ u₃ u₄ +
        Φ x u₁ * Z x d u₂ u₃ u₄ + Φ x u₂ * Z x u₁ d u₃ u₄ + Φ x u₃ * Z x u₁ u₂ d u₄ +
        Φ x u₄ * Z x u₁ u₂ u₃ d := by rfl

/-- A `(0, 4)` tensor field `Z` is **Chaki pseudosymmetric** if
`cov.IsChakiPseudosymmetric04With Z Φ` holds for some `1`-form `Φ`. -/
def IsChakiPseudosymmetric04 : Prop :=
  ∃ Φ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ, cov.IsChakiPseudosymmetric04With Z Φ
theorem isChakiPseudosymmetric04_def : cov.IsChakiPseudosymmetric04 Z ↔
    ∃ Φ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ, cov.IsChakiPseudosymmetric04With Z Φ := by rfl
@[simp, grind =] theorem isChakiPseudosymmetric04_iff : cov.IsChakiPseudosymmetric04 Z ↔
    ∃ Φ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ, cov.IsChakiPseudosymmetric04With Z Φ := by rfl

/-- A `(0, 4)` tensor field `Z` has **recurrent curvature `2`-forms** (Suh–Kwon–Pyo 2003;
Mantica–Suh 2014) with `1`-form `σ` if
`∑_{cyc(u₁,u₂,u₃)} (∇_{u₁} Z)(u₂, u₃, w₁, w₂) = ∑_{cyc(u₁,u₂,u₃)} σ(u₁) Z(u₂, u₃, w₁, w₂)`. -/
def IsRecurrentCurvatureTwoForm04With (σ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ) : Prop :=
  ∀ (x : M) (u₁ u₂ u₃ w₁ w₂ : TangentSpace I x),
    cov.derivFourTensor Z x u₁ u₂ u₃ w₁ w₂ + cov.derivFourTensor Z x u₂ u₃ u₁ w₁ w₂ +
      cov.derivFourTensor Z x u₃ u₁ u₂ w₁ w₂ =
      σ x u₁ * Z x u₂ u₃ w₁ w₂ + σ x u₂ * Z x u₃ u₁ w₁ w₂ + σ x u₃ * Z x u₁ u₂ w₁ w₂
theorem isRecurrentCurvatureTwoForm04With_def (σ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ) :
    cov.IsRecurrentCurvatureTwoForm04With Z σ ↔ ∀ (x : M) (u₁ u₂ u₃ w₁ w₂ : TangentSpace I x),
      cov.derivFourTensor Z x u₁ u₂ u₃ w₁ w₂ + cov.derivFourTensor Z x u₂ u₃ u₁ w₁ w₂ +
        cov.derivFourTensor Z x u₃ u₁ u₂ w₁ w₂ = σ x u₁ * Z x u₂ u₃ w₁ w₂ +
        σ x u₂ * Z x u₃ u₁ w₁ w₂ + σ x u₃ * Z x u₁ u₂ w₁ w₂ := by rfl
@[simp, grind =] theorem isRecurrentCurvatureTwoForm04With_iff
    (σ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ) :
    cov.IsRecurrentCurvatureTwoForm04With Z σ ↔ ∀ (x : M) (u₁ u₂ u₃ w₁ w₂ : TangentSpace I x),
      cov.derivFourTensor Z x u₁ u₂ u₃ w₁ w₂ + cov.derivFourTensor Z x u₂ u₃ u₁ w₁ w₂ +
        cov.derivFourTensor Z x u₃ u₁ u₂ w₁ w₂ = σ x u₁ * Z x u₂ u₃ w₁ w₂ +
        σ x u₂ * Z x u₃ u₁ w₁ w₂ + σ x u₃ * Z x u₁ u₂ w₁ w₂ := by rfl

/-- A `(0, 4)` tensor field `Z` has **recurrent curvature `2`-forms** if
`cov.IsRecurrentCurvatureTwoForm04With Z σ` holds for some `1`-form `σ`. -/
def IsRecurrentCurvatureTwoForm04 : Prop :=
  ∃ σ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ, cov.IsRecurrentCurvatureTwoForm04With Z σ
theorem isRecurrentCurvatureTwoForm04_def : cov.IsRecurrentCurvatureTwoForm04 Z ↔
    ∃ σ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ, cov.IsRecurrentCurvatureTwoForm04With Z σ := by rfl
@[simp, grind =] theorem isRecurrentCurvatureTwoForm04_iff : cov.IsRecurrentCurvatureTwoForm04 Z ↔
    ∃ σ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ, cov.IsRecurrentCurvatureTwoForm04With Z σ := by rfl
end Predicates04

section VenziSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (Z : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)

/-- A `(0, 4)` tensor field `Z` defines a **Venzi space** (Venzi 1985) with `1`-form `σ` if `σ` is
not identically zero on `M` and satisfies the algebraic cyclic relation
`σ(u₁) Z(u₂, u₃, w₁, w₂) + σ(u₂) Z(u₃, u₁, w₁, w₂) + σ(u₃) Z(u₁, u₂, w₁, w₂) = 0`. -/
def IsVenziSpace04With (σ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ) : Prop :=
  (∃ x : M, σ x ≠ 0) ∧ ∀ (x : M) (u₁ u₂ u₃ w₁ w₂ : TangentSpace I x),
    σ x u₁ * Z x u₂ u₃ w₁ w₂ + σ x u₂ * Z x u₃ u₁ w₁ w₂ + σ x u₃ * Z x u₁ u₂ w₁ w₂ = 0
theorem isVenziSpace04With_def (σ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ) :
    IsVenziSpace04With Z σ ↔ (∃ x : M, σ x ≠ 0) ∧
      ∀ (x : M) (u₁ u₂ u₃ w₁ w₂ : TangentSpace I x), σ x u₁ * Z x u₂ u₃ w₁ w₂ +
        σ x u₂ * Z x u₃ u₁ w₁ w₂ + σ x u₃ * Z x u₁ u₂ w₁ w₂ = 0 := by rfl
@[simp, grind =] theorem isVenziSpace04With_iff (σ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ) :
    IsVenziSpace04With Z σ ↔ (∃ x : M, σ x ≠ 0) ∧
      ∀ (x : M) (u₁ u₂ u₃ w₁ w₂ : TangentSpace I x), σ x u₁ * Z x u₂ u₃ w₁ w₂ +
        σ x u₂ * Z x u₃ u₁ w₁ w₂ + σ x u₃ * Z x u₁ u₂ w₁ w₂ = 0 := by rfl

/-- A `(0, 4)` tensor field `Z` defines a **Venzi space** if `IsVenziSpace04With Z σ` holds for
some `1`-form `σ`. -/
def IsVenziSpace04 : Prop := ∃ σ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ, IsVenziSpace04With Z σ
theorem isVenziSpace04_def : IsVenziSpace04 Z ↔
    ∃ σ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ, IsVenziSpace04With Z σ := by rfl
@[simp, grind =] theorem isVenziSpace04_iff : IsVenziSpace04 Z ↔
    ∃ σ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ, IsVenziSpace04With Z σ := by rfl
theorem IsVenziSpace04With.isVenziSpace04 {Z} {σ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ}
    (h : IsVenziSpace04With Z σ) : IsVenziSpace04 Z := ⟨σ, h⟩

/-- For any not-identically-zero `1`-form `σ` and any `1`-form `τ`, the Kulkarni–Nomizu product
`(σ ⊗ σ) ⊙ (τ ⊗ τ)` satisfies `IsVenziSpace04With` with `σ`. -/
theorem isVenziSpace04With_kulkarniNomizu_smulRight
    {σ τ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ} (hσ : ∃ x : M, σ x ≠ 0) : IsVenziSpace04With
      (fun x ↦ kulkarniNomizu ((σ x).smulRight (σ x)) ((τ x).smulRight (τ x))) σ :=
  ⟨hσ, fun x u₁ u₂ u₃ w₁ w₂ ↦ by
    simp only [kulkarniNomizu_apply, LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul]
    ring⟩

end VenziSpace

section ChakiPseudoRicci

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [ContMDiffCovariantDerivative cov ∞]

/-- A smooth connection `cov` is **Chaki pseudo-Ricci-symmetric** (1988) with `1`-form `Φ` if
`(∇_d Ric)(u, v) = 2 Φ(d) Ric(u, v) + Φ(u) Ric(d, v) + Φ(v) Ric(u, d)` everywhere on `M`. -/
def IsChakiPseudoRicciSymmetricWith (Φ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ) : Prop :=
  ∀ (x : M) (d u v : TangentSpace I x), cov.derivRicciTensor x u v d =
    2 * Φ x d * cov.ricciTensor x u v + Φ x u * cov.ricciTensor x d v +
      Φ x v * cov.ricciTensor x u d
theorem isChakiPseudoRicciSymmetricWith_def (Φ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ) :
    cov.IsChakiPseudoRicciSymmetricWith Φ ↔ ∀ (x : M) (d u v : TangentSpace I x),
      cov.derivRicciTensor x u v d = 2 * Φ x d * cov.ricciTensor x u v +
        Φ x u * cov.ricciTensor x d v + Φ x v * cov.ricciTensor x u d := by rfl
@[simp, grind =] theorem isChakiPseudoRicciSymmetricWith_iff
    (Φ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ) :
    cov.IsChakiPseudoRicciSymmetricWith Φ ↔ ∀ (x : M) (d u v : TangentSpace I x),
      cov.derivRicciTensor x u v d = 2 * Φ x d * cov.ricciTensor x u v +
        Φ x u * cov.ricciTensor x d v + Φ x v * cov.ricciTensor x u d := by rfl

/-- A smooth connection `cov` is **Chaki pseudo-Ricci-symmetric** if
`cov.IsChakiPseudoRicciSymmetricWith Φ` holds for some `1`-form `Φ`. -/
def IsChakiPseudoRicciSymmetric : Prop :=
  ∃ Φ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ, cov.IsChakiPseudoRicciSymmetricWith Φ
theorem isChakiPseudoRicciSymmetric_def : cov.IsChakiPseudoRicciSymmetric ↔
    ∃ Φ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ, cov.IsChakiPseudoRicciSymmetricWith Φ := by rfl
@[simp, grind =] theorem isChakiPseudoRicciSymmetric_iff : cov.IsChakiPseudoRicciSymmetric ↔
    ∃ Φ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ, cov.IsChakiPseudoRicciSymmetricWith Φ := by rfl

end ChakiPseudoRicci

/-! ### 3. Hierarchy Implications, Mantica–Suh Cyclic Identities, and Gray Polarization -/

section HierarchyAndPolarization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}

section
variable {B : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
theorem IsRecurrent02With.isRecurrent02 {σ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ}
    (h : cov.IsRecurrent02With B σ) : cov.IsRecurrent02 B := ⟨σ, h⟩
theorem IsRecurrentOneForm02With.isRecurrentOneForm02 {σ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ}
    (h : cov.IsRecurrentOneForm02With B σ) : cov.IsRecurrentOneForm02 B := ⟨σ, h⟩
theorem isRecurrent02With_zero_of_derivBilinearTensor_eq_zero
    (h : ∀ x : M, cov.derivBilinearTensor B x = 0) :
    cov.IsRecurrent02With B 0 := fun x _ _ _ ↦ by simp [h x]
theorem IsRecurrent02With.isRecurrentOneForm02With {σ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ}
    (h : cov.IsRecurrent02With B σ) :
    cov.IsRecurrentOneForm02With B σ := fun x u₁ u₂ w ↦ by rw [h x u₁ u₂ w, h x u₂ u₁ w]
/-- Every Codazzi `(0, 2)` tensor field has closed (`σ = 0`) associated `1`-forms. -/
theorem IsCodazziTensor02.isRecurrentOneForm02With_zero (h : cov.IsCodazziTensor02 B) :
    cov.IsRecurrentOneForm02With B 0 := fun x u₁ u₂ w ↦ by rw [h x u₁ u₂ w]; simp
/-- **Gray's diagonal polarization equivalence** (1978): a symmetric `(0, 2)` tensor field `B` is
cyclic-parallel if and only if `(∇_u B)(u, u) = 0` for every tangent vector `u`. -/
theorem isCyclicParallel02_iff_self
    (hsymm : ∀ (x : M) (u v : TangentSpace I x), B x u v = B x v u) : cov.IsCyclicParallel02 B ↔
      ∀ (x : M) (u : TangentSpace I x), cov.derivBilinearTensor B x u u u = 0 := by
  refine ⟨fun h x u ↦ by linarith [h x u u u], fun h x u₁ u₂ u₃ ↦ ?_⟩
  have hc (a b c : TangentSpace I x) :
      cov.derivBilinearTensor B x a b c = cov.derivBilinearTensor B x b a c :=
    congrArg (· c) (cov.derivBilinearTensor_apply_comm hsymm a b)
  have h123 := h x (u₁ + u₂ + u₃); have h12 := h x (u₁ + u₂); have h23 := h x (u₂ + u₃)
  have h31 := h x (u₃ + u₁); have h1 := h x u₁; have h2 := h x u₂; have h3 := h x u₃
  simp only [map_add, _root_.add_apply, hc u₂ u₁, hc u₃ u₁, hc u₃ u₂] at h123 h12 h23 h31 ⊢
  linarith
theorem isCyclicParallel02_of_derivBilinearTensor_eq_zero
    (h : ∀ x : M, cov.derivBilinearTensor B x = 0) :
    cov.IsCyclicParallel02 B := fun x _ _ _ ↦ by simp [h x]
theorem isCodazziTensor02_of_derivBilinearTensor_eq_zero
    (h : ∀ x : M, cov.derivBilinearTensor B x = 0) :
    cov.IsCodazziTensor02 B := fun x _ _ _ ↦ by simp [h x]
end

section
variable {Z : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
  TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ}
theorem IsRecurrent04With.isRecurrent04 {σ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ}
    (h : cov.IsRecurrent04With Z σ) : cov.IsRecurrent04 Z := ⟨σ, h⟩
theorem IsWeaklySymmetric04With.isWeaklySymmetric04
    {P Φ Ψ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ} (h : cov.IsWeaklySymmetric04With Z P Φ Ψ) :
    cov.IsWeaklySymmetric04 Z := ⟨P, Φ, Ψ, h⟩
theorem IsChakiPseudosymmetric04With.isChakiPseudosymmetric04
    {Φ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ} (h : cov.IsChakiPseudosymmetric04With Z Φ) :
    cov.IsChakiPseudosymmetric04 Z := ⟨Φ, h⟩
theorem IsRecurrentCurvatureTwoForm04With.isRecurrentCurvatureTwoForm04
    {σ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ} (h : cov.IsRecurrentCurvatureTwoForm04With Z σ) :
    cov.IsRecurrentCurvatureTwoForm04 Z := ⟨σ, h⟩
theorem isRecurrent04With_zero_of_derivFourTensor_eq_zero
    (h : ∀ (x : M) (d : TangentSpace I x), cov.derivFourTensor Z x d = 0) :
    cov.IsRecurrent04With Z 0 := fun x d ↦ by simp [h x d]
/-- Every Ruse–Walker recurrent `(0, 4)` tensor with `1`-form `σ` is Tamássy–Binh weakly symmetric
with `(σ, 0, 0)`. -/
theorem IsRecurrent04With.isWeaklySymmetric04With {σ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ}
    (h : cov.IsRecurrent04With Z σ) :
    cov.IsWeaklySymmetric04With Z σ 0 0 := fun x d u₁ u₂ u₃ u₄ ↦ by
  rw [(cov.isRecurrent04With_iff_apply Z σ).1 h x d u₁ u₂ u₃ u₄]; simp
theorem IsRecurrent04.isWeaklySymmetric04 (h : cov.IsRecurrent04 Z) :
    cov.IsWeaklySymmetric04 Z :=
  let ⟨_, hσ⟩ := h; hσ.isWeaklySymmetric04With.isWeaklySymmetric04
/-- **Chaki pseudosymmetry implies Tamássy–Binh weak symmetry** with `(P, Φ, Ψ) = (2 • Φ, Φ, Φ)`. -/
theorem IsChakiPseudosymmetric04With.isWeaklySymmetric04With
    {Φ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ} (h : cov.IsChakiPseudosymmetric04With Z Φ) :
    cov.IsWeaklySymmetric04With Z ((2 : ℝ) • Φ) Φ Φ := fun x d u₁ u₂ u₃ u₄ ↦ by
  rw [h x d u₁ u₂ u₃ u₄]; simp only [Pi.smul_apply, LinearMap.smul_apply, smul_eq_mul]; ring
/-- Every Chaki pseudosymmetric `(0, 4)` tensor field is Tamássy–Binh weakly symmetric. -/
theorem IsChakiPseudosymmetric04.isWeaklySymmetric04 (h : cov.IsChakiPseudosymmetric04 Z) :
    cov.IsWeaklySymmetric04 Z :=
  let ⟨_, hΦ⟩ := h; hΦ.isWeaklySymmetric04With.isWeaklySymmetric04
theorem IsRecurrent04With.isRecurrentCurvatureTwoForm04With
    {σ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ} (h : cov.IsRecurrent04With Z σ) :
    cov.IsRecurrentCurvatureTwoForm04With Z σ := fun x u₁ u₂ u₃ w₁ w₂ ↦ by
  have ha := (cov.isRecurrent04With_iff_apply Z σ).1 h
  rw [ha x u₁ u₂ u₃ w₁ w₂, ha x u₂ u₃ u₁ w₁ w₂, ha x u₃ u₁ u₂ w₁ w₂]
/-- **Mantica–Suh theorem** (2014): if `Z` is skew-symmetric in its first and last pairs and obeys
the algebraic first Bianchi identity, then `IsWeaklySymmetric04With cov Z P Φ Ψ` implies
`IsRecurrentCurvatureTwoForm04With cov Z (P - 2 • Ψ)`. -/
theorem IsWeaklySymmetric04With.isRecurrentCurvatureTwoForm04With
    {P Φ Ψ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ} (hW : cov.IsWeaklySymmetric04With Z P Φ Ψ)
    (hfirst : ∀ x a b c d, Z x a b c d = -Z x b a c d)
    (hlast : ∀ x a b c d, Z x a b c d = -Z x a b d c)
    (hbianchi : ∀ x a b c d, Z x a b c d + Z x b c a d + Z x c a b d = 0) :
    cov.IsRecurrentCurvatureTwoForm04With Z (P - (2 : ℝ) • Ψ) := by
  intro x u₁ u₂ u₃ w₁ w₂
  rw [hW x u₁ u₂ u₃ w₁ w₂, hW x u₂ u₃ u₁ w₁ w₂, hW x u₃ u₁ u₂ w₁ w₂]
  simp only [Pi.sub_apply, Pi.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  linear_combination 2 * Ψ x u₃ * hfirst x u₂ u₁ w₁ w₂ + 2 * Ψ x u₂ * hfirst x u₁ u₃ w₁ w₂ +
    2 * Ψ x u₁ * hfirst x u₃ u₂ w₁ w₂ + Φ x w₂ * (hlast x u₂ u₃ w₁ u₁ +
      hlast x u₃ u₁ w₁ u₂ + hlast x u₁ u₂ w₁ u₃) + Φ x w₁ * hbianchi x u₂ u₃ u₁ w₂ -
    Φ x w₂ * hbianchi x u₂ u₃ u₁ w₁
/-- Any Chaki pseudosymmetric algebraic curvature tensor satisfies the differential second Bianchi
identity `∑_{cyc(u₁,u₂,u₃)} (∇_{u₁} Z)(u₂, u₃, w₁, w₂) = 0`. -/
theorem IsChakiPseudosymmetric04With.derivFourTensor_cyclic_eq_zero
    {Φ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ} (hC : cov.IsChakiPseudosymmetric04With Z Φ)
    (hfirst : ∀ x a b c d, Z x a b c d = -Z x b a c d)
    (hlast : ∀ x a b c d, Z x a b c d = -Z x a b d c)
    (hbianchi : ∀ x a b c d, Z x a b c d + Z x b c a d + Z x c a b d = 0)
    (x : M) (u₁ u₂ u₃ w₁ w₂ : TangentSpace I x) :
    cov.derivFourTensor Z x u₁ u₂ u₃ w₁ w₂ + cov.derivFourTensor Z x u₂ u₃ u₁ w₁ w₂ +
      cov.derivFourTensor Z x u₃ u₁ u₂ w₁ w₂ = 0 := by
  simpa [sub_self] using hC.isWeaklySymmetric04With.isRecurrentCurvatureTwoForm04With
    hfirst hlast hbianchi x u₁ u₂ u₃ w₁ w₂
theorem IsVenziSpace04With.isRecurrentCurvatureTwoForm04With_of_cyclic_eq_zero
    {σ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ} (hV : IsVenziSpace04With Z σ)
    (hcyc : ∀ (x : M) (u₁ u₂ u₃ w₁ w₂ : TangentSpace I x),
      cov.derivFourTensor Z x u₁ u₂ u₃ w₁ w₂ + cov.derivFourTensor Z x u₂ u₃ u₁ w₁ w₂ +
        cov.derivFourTensor Z x u₃ u₁ u₂ w₁ w₂ = 0) :
    cov.IsRecurrentCurvatureTwoForm04With Z σ :=
  fun x u₁ u₂ u₃ w₁ w₂ ↦ by rw [hcyc x u₁ u₂ u₃ w₁ w₂, hV.2 x u₁ u₂ u₃ w₁ w₂]
theorem isVenziSpace04With_iff_isRecurrentCurvatureTwoForm04With
    {σ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ}
    (hcyc : ∀ (x : M) (u₁ u₂ u₃ w₁ w₂ : TangentSpace I x),
      cov.derivFourTensor Z x u₁ u₂ u₃ w₁ w₂ + cov.derivFourTensor Z x u₂ u₃ u₁ w₁ w₂ +
        cov.derivFourTensor Z x u₃ u₁ u₂ w₁ w₂ = 0) : IsVenziSpace04With Z σ ↔
      (∃ x : M, σ x ≠ 0) ∧ cov.IsRecurrentCurvatureTwoForm04With Z σ :=
  ⟨fun hV ↦ ⟨hV.1, hV.isRecurrentCurvatureTwoForm04With_of_cyclic_eq_zero hcyc⟩,
   fun ⟨hne, hR⟩ ↦ ⟨hne, fun x u₁ u₂ u₃ w₁ w₂ ↦ by
     rw [← hR x u₁ u₂ u₃ w₁ w₂, hcyc x u₁ u₂ u₃ w₁ w₂]⟩⟩
end
end HierarchyAndPolarization

section ChakiPseudoRicciImplications
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  [ContMDiffCovariantDerivative cov ∞]

theorem IsChakiPseudoRicciSymmetricWith.isChakiPseudoRicciSymmetric
    {Φ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ} (h : cov.IsChakiPseudoRicciSymmetricWith Φ) :
    cov.IsChakiPseudoRicciSymmetric := ⟨Φ, h⟩
/-- **Chaki pseudo-Ricci symmetry implies recurrent Ricci `1`-forms** when `cov.ricciTensor` is
symmetric: `(∇_{u₁} Ric)(u₂, w) - (∇_{u₂} Ric)(u₁, w) = Φ(u₁) Ric(u₂, w) - Φ(u₂) Ric(u₁, w)`. -/
theorem IsChakiPseudoRicciSymmetricWith.isRecurrentOneForm02With
    {Φ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ} (h : cov.IsChakiPseudoRicciSymmetricWith Φ)
    (hsymm : ∀ (x : M) (u v : TangentSpace I x), cov.ricciTensor x u v = cov.ricciTensor x v u) :
    cov.IsRecurrentOneForm02With (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap) Φ := by
  intro x u₁ u₂ w
  simp only [← cov.derivRicciTensor_def x, LinearMap.toContinuousBilinearMap_apply]
  rw [h x u₁ u₂ w, h x u₂ u₁ w, hsymm x u₂ u₁]; ring
theorem IsChakiPseudoRicciSymmetric.isRecurrentOneForm02
    (h : cov.IsChakiPseudoRicciSymmetric)
    (hsymm : ∀ (x : M) (u v : TangentSpace I x), cov.ricciTensor x u v = cov.ricciTensor x v u) :
    cov.IsRecurrentOneForm02 (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap) :=
  let ⟨_, hΦ⟩ := h; (hΦ.isRecurrentOneForm02With hsymm).isRecurrentOneForm02
end ChakiPseudoRicciImplications
end CovariantDerivative

/-! ### 4. Metric-Compatible Lowering, Second Bianchi, Venzi `R`-Spaces, and Curvature Derivatives
-/

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

section MetricBilin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}

/-- For a `g`-compatible connection, `derivBilinForm` of `g` vanishes in every direction. -/
theorem IsMetricCompatible.derivBilinForm_toBilinForm_eq_zero
    (hcov : g.IsMetricCompatible cov) (x : M) (d : TangentSpace I x) :
    cov.derivBilinForm (fun y ↦ (g y).toBilinForm.toContinuousBilinearMap) x d = 0 := by
  rw [show (fun y ↦ (g y).toBilinForm.toContinuousBilinearMap) =
      (g : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) from by funext y; ext; rfl]
  exact cov.derivBilinForm_eq_zero_of_derivBilinearTensor_eq_zero
    (isMetricCompatible_iff_derivBilinearTensor_eq_zero.mp hcov x) d

/-- For a `g`-compatible connection, `g ⊙ g` has identically zero covariant derivative. -/
theorem IsMetricCompatible.derivFourTensor_kulkarniNomizu_self_eq_zero
    (hcov : g.IsMetricCompatible cov) (x : M) (d : TangentSpace I x) :
    cov.derivFourTensor (fun y ↦ kulkarniNomizu (g y).toBilinForm (g y).toBilinForm) x d = 0 := by
  have hg : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄,
      MDiffAt (T% σ) x → MDiffAt (T% τ) x → MDiffAt (fun y ↦ g y (σ y) (τ y)) x :=
    fun _ _ h₁ h₂ ↦ g.mdifferentiableAt_apply (by simp) h₁ h₂
  rw [cov.derivFourTensor_kulkarniNomizu hg hg d, hcov.derivBilinForm_toBilinForm_eq_zero x d]; simp
end MetricBilin

section CurvatureDerivatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  [ContMDiffCovariantDerivative cov ∞]

/-- **Metric-compatible lowering of `derivCurvatureTensor`**: for any smooth `g`-compatible
connection `cov`, `(∇_d Rm)(u, v, w, z) = g((∇_d R)(u, v) w, z)`. -/
theorem IsMetricCompatible.derivFourTensor_riemannTensor
    (hcov : g.IsMetricCompatible cov) (x : M) (d u v w z : TangentSpace I x) :
    cov.derivFourTensor (g.riemannTensor cov) x d u v w z =
      g x (cov.derivCurvatureTensor cov x d u v w) z := by
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ z
  rw [cov.derivFourTensor_apply
      (fun _ _ _ _ h₁ h₂ h₃ h₄ ↦ g.mdifferentiableAt_riemannTensor_apply cov h₁ h₂ h₃ h₄)
      (hU.mdifferentiableAt (by simp)) (hV.mdifferentiableAt (by simp))
      (hW.mdifferentiableAt (by simp)) (hZ.mdifferentiableAt (by simp)) d,
    hcov.apply_derivCurvatureTensor cov x d hU hV hW hZ]; simp only [riemannTensor_apply]

theorem IsMetricCompatible.derivFourTensor_riemannTensor_antisymm_first
    (hcov : g.IsMetricCompatible cov) (x : M) (d u v w z : TangentSpace I x) :
    cov.derivFourTensor (g.riemannTensor cov) x d u v w z =
      -cov.derivFourTensor (g.riemannTensor cov) x d v u w z := by
  rw [hcov.derivFourTensor_riemannTensor, hcov.derivFourTensor_riemannTensor,
    cov.derivCurvatureTensor_antisymm cov x d u v, LinearMap.neg_apply, map_neg, _root_.neg_apply]

theorem IsMetricCompatible.derivFourTensor_riemannTensor_antisymm_last
    (hcov : g.IsMetricCompatible cov) (x : M) (d u v w z : TangentSpace I x) :
    cov.derivFourTensor (g.riemannTensor cov) x d u v w z =
      -cov.derivFourTensor (g.riemannTensor cov) x d u v z w := by
  rw [hcov.derivFourTensor_riemannTensor, hcov.derivFourTensor_riemannTensor,
    hcov.apply_derivCurvatureTensor_eq_neg cov x d u v w z, g.apply_comm x w]

theorem IsMetricCompatible.derivFourTensor_riemannTensor_swap_pairs
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0)
    (x : M) (d u v w z : TangentSpace I x) :
    cov.derivFourTensor (g.riemannTensor cov) x d u v w z =
      cov.derivFourTensor (g.riemannTensor cov) x d w z u v := by
  rw [hcov.derivFourTensor_riemannTensor, hcov.derivFourTensor_riemannTensor]
  exact hcov.apply_derivCurvatureTensor_swap_pairs ht x d u v w z

/-- **Second Bianchi identity for the lowered `(0, 4)` Riemann tensor**: for a smooth torsion-free
`g`-compatible connection `cov`,
`∇_{u₁} Rm(u₂, u₃, w₁, w₂) + ∇_{u₂} Rm(u₃, u₁, w₁, w₂) + ∇_{u₃} Rm(u₁, u₂, w₁, w₂) = 0`. -/
theorem IsMetricCompatible.derivFourTensor_riemannTensor_cyclic_eq_zero
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0)
    (x : M) (u₁ u₂ u₃ w₁ w₂ : TangentSpace I x) :
    cov.derivFourTensor (g.riemannTensor cov) x u₁ u₂ u₃ w₁ w₂ +
      cov.derivFourTensor (g.riemannTensor cov) x u₂ u₃ u₁ w₁ w₂ +
      cov.derivFourTensor (g.riemannTensor cov) x u₃ u₁ u₂ w₁ w₂ = 0 := by
  simp only [hcov.derivFourTensor_riemannTensor]
  simpa only [LinearMap.add_apply, LinearMap.zero_apply, map_add, map_zero, _root_.add_apply,
    _root_.zero_apply] using congrArg (fun L ↦ g x (L w₁) w₂)
      (cov.derivCurvatureTensor_cyclic_eq_zero cov ht x u₁ u₂ u₃)

theorem IsLeviCivitaConnection.derivFourTensor_riemannTensor_cyclic_eq_zero
    (hcov : g.IsLeviCivitaConnection cov) (x : M) (u₁ u₂ u₃ w₁ w₂ : TangentSpace I x) :
    cov.derivFourTensor (g.riemannTensor cov) x u₁ u₂ u₃ w₁ w₂ +
      cov.derivFourTensor (g.riemannTensor cov) x u₂ u₃ u₁ w₁ w₂ +
      cov.derivFourTensor (g.riemannTensor cov) x u₃ u₁ u₂ w₁ w₂ = 0 :=
  hcov.isMetricCompatible.derivFourTensor_riemannTensor_cyclic_eq_zero hcov.torsion x u₁ u₂ u₃ w₁ w₂

/-- **Every Venzi `R`-space has recurrent curvature `2`-forms** for any smooth torsion-free
`g`-compatible connection `cov`. -/
theorem IsMetricCompatible.isRecurrentCurvatureTwoForm04With_riemannTensor_of_isVenziSpace04With
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0)
    {σ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ} (hV : IsVenziSpace04With (g.riemannTensor cov) σ) :
    cov.IsRecurrentCurvatureTwoForm04With (g.riemannTensor cov) σ :=
  hV.isRecurrentCurvatureTwoForm04With_of_cyclic_eq_zero
    (hcov.derivFourTensor_riemannTensor_cyclic_eq_zero ht)
theorem IsMetricCompatible.isRecurrentCurvatureTwoForm04_riemannTensor_of_isVenziSpace04
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0)
    (hV : IsVenziSpace04 (g.riemannTensor cov)) :
    cov.IsRecurrentCurvatureTwoForm04 (g.riemannTensor cov) := by
  obtain ⟨σ, hσ⟩ := hV
  exact (hcov.isRecurrentCurvatureTwoForm04With_riemannTensor_of_isVenziSpace04With ht
    hσ).isRecurrentCurvatureTwoForm04
theorem IsMetricCompatible.isVenziSpace04With_riemannTensor_iff
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0)
    (σ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ) : IsVenziSpace04With (g.riemannTensor cov) σ ↔
      (∃ x : M, σ x ≠ 0) ∧ cov.IsRecurrentCurvatureTwoForm04With (g.riemannTensor cov) σ :=
  isVenziSpace04With_iff_isRecurrentCurvatureTwoForm04With
    (hcov.derivFourTensor_riemannTensor_cyclic_eq_zero ht)
theorem IsMetricCompatible.isRecurrentOneForm02With_ricciTensor_of_isChakiPseudoRicciSymmetricWith
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0)
    {Φ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ} (hC : cov.IsChakiPseudoRicciSymmetricWith Φ) :
    cov.IsRecurrentOneForm02With (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap) Φ :=
  hC.isRecurrentOneForm02With (hcov.ricciTensor_comm ht)

/-- **Covariant derivative of the `(0, 4)` Weyl conformal tensor** for a `g`-compatible connection:
`∇_d W = ∇_d Rm - (∇_d P) ⊙ g`. -/
theorem IsMetricCompatible.derivFourTensor_weylTensor
    (hcov : g.IsMetricCompatible cov) (x : M) (d : TangentSpace I x) :
    cov.derivFourTensor (g.weylTensor cov) x d =
      cov.derivFourTensor (g.riemannTensor cov) x d - kulkarniNomizu
        (cov.derivBilinForm (fun y ↦ (g.schoutenTensor cov y).toContinuousBilinearMap) x d)
        (g x).toBilinForm := by
  have hP : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ (g.schoutenTensor cov y) (σ y) (τ y)) x :=
    fun _ _ h₁ h₂ ↦ g.mdifferentiableAt_schoutenTensor_apply cov h₁ h₂
  have hg : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄,
      MDiffAt (T% σ) x → MDiffAt (T% τ) x → MDiffAt (fun y ↦ g y (σ y) (τ y)) x :=
    fun _ _ h₁ h₂ ↦ g.mdifferentiableAt_apply (by simp) h₁ h₂
  rw [show g.weylTensor cov =
      fun y ↦ g.riemannTensor cov y - kulkarniNomizu (g.schoutenTensor cov y) (g y).toBilinForm
      from funext (g.weylTensor_def cov),
    cov.derivFourTensor_sub (fun _ _ _ _ h₁ h₂ h₃ h₄ ↦
      g.mdifferentiableAt_riemannTensor_apply cov h₁ h₂ h₃ h₄)
      (CovariantDerivative.mdifferentiableAt_kulkarniNomizu_apply hP hg) d,
    cov.derivFourTensor_kulkarniNomizu hP hg d, hcov.derivBilinForm_toBilinForm_eq_zero x d]; simp

/-- Pointwise evaluation of `∇_d W` via `derivCurvatureTensor` and `derivSchoutenTensor`. -/
theorem IsMetricCompatible.derivFourTensor_weylTensor_apply
    (hcov : g.IsMetricCompatible cov) (x : M) (d u v w z : TangentSpace I x) :
    cov.derivFourTensor (g.weylTensor cov) x d u v w z =
      g x (cov.derivCurvatureTensor cov x d u v w) z -
        (g.derivSchoutenTensor cov x u z d * g x v w + g.derivSchoutenTensor cov x v w d * g x u z -
          g.derivSchoutenTensor cov x u w d * g x v z -
          g.derivSchoutenTensor cov x v z d * g x u w) := by
  rw [hcov.derivFourTensor_weylTensor x d, LinearMap.sub_apply, LinearMap.sub_apply,
    LinearMap.sub_apply, LinearMap.sub_apply, hcov.derivFourTensor_riemannTensor]
  simp only [kulkarniNomizu_apply, derivBilinForm_apply, ← g.derivSchoutenTensor_def cov x,
    ContinuousLinearMap.toBilinForm_apply]
theorem IsLeviCivitaConnection.derivFourTensor_weylTensor
    (hcov : g.IsLeviCivitaConnection cov) (x : M) (d : TangentSpace I x) :
    cov.derivFourTensor (g.weylTensor cov) x d =
      cov.derivFourTensor (g.riemannTensor cov) x d - kulkarniNomizu
        (cov.derivBilinForm (fun y ↦ (g.schoutenTensor cov y).toContinuousBilinearMap) x d)
        (g x).toBilinForm := hcov.isMetricCompatible.derivFourTensor_weylTensor x d
theorem IsLeviCivitaConnection.derivFourTensor_weylTensor_apply
    (hcov : g.IsLeviCivitaConnection cov) (x : M) (d u v w z : TangentSpace I x) :
    cov.derivFourTensor (g.weylTensor cov) x d u v w z =
      g x (cov.derivCurvatureTensor cov x d u v w) z -
        (g.derivSchoutenTensor cov x u z d * g x v w + g.derivSchoutenTensor cov x v w d * g x u z -
          g.derivSchoutenTensor cov x u w d * g x v z -
          g.derivSchoutenTensor cov x v z d * g x u w) :=
  hcov.isMetricCompatible.derivFourTensor_weylTensor_apply x d u v w z

/-- **Covariant derivative of Yano's `(0, 4)` concircular tensor** for a `g`-compatible connection:
`∇_d W_concirc = ∇_d Rm - (d(Scal)(d) / (2 n (n - 1))) • (g ⊙ g)`. -/
theorem IsMetricCompatible.derivFourTensor_concircularTensor
    (hcov : g.IsMetricCompatible cov) (x : M) (d : TangentSpace I x) :
    cov.derivFourTensor (g.concircularTensor cov) x d =
      cov.derivFourTensor (g.riemannTensor cov) x d -
        (mvfderiv I (g.scalarCurvature cov) x d / (2 * (Module.finrank ℝ (TangentSpace I x) : ℝ) *
          ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 1))) •
          kulkarniNomizu (g x).toBilinForm (g x).toBilinForm := by
  let c : ℝ := (2 * (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1))⁻¹
  have hS := (g.contMDiff_scalarCurvature cov).mdifferentiableAt (by simp) (x := x)
  have hf : MDiffAt (fun y ↦ g.scalarCurvature cov y * c) x := hS.mul mdifferentiableAt_const
  have hg : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ (g y).toBilinForm (σ y) (τ y)) x :=
    fun _ _ h₁ h₂ ↦ g.mdifferentiableAt_apply (by simp) h₁ h₂
  have hgK := CovariantDerivative.mdifferentiableAt_kulkarniNomizu_apply hg hg
  rw [show g.concircularTensor cov = fun y ↦ g.riemannTensor cov y -
      (g.scalarCurvature cov y * c) • kulkarniNomizu (g y).toBilinForm (g y).toBilinForm from
      funext fun y ↦ by simp only [c, g.concircularTensor_def cov y, TauCeti.finrank_tangentSpace,
        div_eq_mul_inv],
    cov.derivFourTensor_sub (fun _ _ _ _ h₁ h₂ h₃ h₄ ↦
      g.mdifferentiableAt_riemannTensor_apply cov h₁ h₂ h₃ h₄)
      (fun _ _ _ _ h₁ h₂ h₃ h₄ ↦ hf.mul (hgK h₁ h₂ h₃ h₄)) d,
    cov.derivFourTensor_smul_fun hf hgK d, hcov.derivFourTensor_kulkarniNomizu_self_eq_zero x d,
    mvfderiv_fun_mul hS mdifferentiableAt_const]
  simp only [c, mvfderiv_const, smul_apply, TauCeti.finrank_tangentSpace, div_eq_mul_inv,
    smul_zero, add_zero, zero_add, smul_eq_mul]; rw [mul_comm]
theorem IsMetricCompatible.derivFourTensor_concircularTensor_apply
    (hcov : g.IsMetricCompatible cov) (x : M) (d u v w z : TangentSpace I x) :
    cov.derivFourTensor (g.concircularTensor cov) x d u v w z =
      g x (cov.derivCurvatureTensor cov x d u v w) z -
        (mvfderiv I (g.scalarCurvature cov) x d / (2 * (Module.finrank ℝ (TangentSpace I x) : ℝ) *
          ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 1))) *
          kulkarniNomizu (g x).toBilinForm (g x).toBilinForm u v w z := by
  rw [hcov.derivFourTensor_concircularTensor x d]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    hcov.derivFourTensor_riemannTensor]
theorem IsLeviCivitaConnection.derivFourTensor_concircularTensor
    (hcov : g.IsLeviCivitaConnection cov) (x : M) (d : TangentSpace I x) :
    cov.derivFourTensor (g.concircularTensor cov) x d =
      cov.derivFourTensor (g.riemannTensor cov) x d -
        (mvfderiv I (g.scalarCurvature cov) x d / (2 * (Module.finrank ℝ (TangentSpace I x) : ℝ) *
          ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 1))) •
          kulkarniNomizu (g x).toBilinForm (g x).toBilinForm :=
  hcov.isMetricCompatible.derivFourTensor_concircularTensor x d
theorem IsLeviCivitaConnection.derivFourTensor_concircularTensor_apply
    (hcov : g.IsLeviCivitaConnection cov) (x : M) (d u v w z : TangentSpace I x) :
    cov.derivFourTensor (g.concircularTensor cov) x d u v w z =
      g x (cov.derivCurvatureTensor cov x d u v w) z -
        (mvfderiv I (g.scalarCurvature cov) x d / (2 * (Module.finrank ℝ (TangentSpace I x) : ℝ) *
          ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 1))) *
          kulkarniNomizu (g x).toBilinForm (g x).toBilinForm u v w z :=
  hcov.isMetricCompatible.derivFourTensor_concircularTensor_apply x d u v w z

/-- **Covariant derivative of Ishii's `(0, 4)` conharmonic tensor** for a `g`-compatible connection:
`∇_d K = ∇_d Rm - (n - 2)⁻¹ • ((∇_d Ric) ⊙ g)`. -/
theorem IsMetricCompatible.derivFourTensor_conharmonicTensor
    (hcov : g.IsMetricCompatible cov) (x : M) (d : TangentSpace I x) :
    cov.derivFourTensor (g.conharmonicTensor cov) x d =
      cov.derivFourTensor (g.riemannTensor cov) x d -
        ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 2)⁻¹ • kulkarniNomizu
          (cov.derivBilinForm (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap) x d)
          (g x).toBilinForm := by
  let c : ℝ := ((Module.finrank ℝ E : ℝ) - 2)⁻¹
  have hRic : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ cov.ricciTensor y (σ y) (τ y)) x :=
    fun _ _ h₁ h₂ ↦ cov.mdifferentiableAt_ricciTensor_apply h₁ h₂
  have hg : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ (g y).toBilinForm (σ y) (τ y)) x :=
    fun _ _ h₁ h₂ ↦ g.mdifferentiableAt_apply (by simp) h₁ h₂
  have hKR := CovariantDerivative.mdifferentiableAt_kulkarniNomizu_apply hRic hg
  rw [show g.conharmonicTensor cov =
      fun y ↦ g.riemannTensor cov y - c • kulkarniNomizu (cov.ricciTensor y) (g y).toBilinForm
      from funext fun y ↦ by simp only [c, g.conharmonicTensor_def cov y,
        TauCeti.finrank_tangentSpace],
    cov.derivFourTensor_sub (fun _ _ _ _ h₁ h₂ h₃ h₄ ↦
      g.mdifferentiableAt_riemannTensor_apply cov h₁ h₂ h₃ h₄)
      (fun _ _ _ _ h₁ h₂ h₃ h₄ ↦ mdifferentiableAt_const.mul (hKR h₁ h₂ h₃ h₄)) d,
    cov.derivFourTensor_smul_const c hKR d, cov.derivFourTensor_kulkarniNomizu hRic hg d,
    hcov.derivBilinForm_toBilinForm_eq_zero x d]
  simp [c, TauCeti.finrank_tangentSpace]
theorem IsMetricCompatible.derivFourTensor_conharmonicTensor_apply
    (hcov : g.IsMetricCompatible cov) (x : M) (d u v w z : TangentSpace I x) :
    cov.derivFourTensor (g.conharmonicTensor cov) x d u v w z =
      g x (cov.derivCurvatureTensor cov x d u v w) z -
        ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 2)⁻¹ *
          (cov.derivRicciTensor x u z d * g x v w + cov.derivRicciTensor x v w d * g x u z -
            cov.derivRicciTensor x u w d * g x v z - cov.derivRicciTensor x v z d * g x u w) := by
  rw [hcov.derivFourTensor_conharmonicTensor x d]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, kulkarniNomizu_apply,
    derivBilinForm_apply, ← cov.derivRicciTensor_def x, ContinuousLinearMap.toBilinForm_apply,
    hcov.derivFourTensor_riemannTensor]
theorem IsLeviCivitaConnection.derivFourTensor_conharmonicTensor
    (hcov : g.IsLeviCivitaConnection cov) (x : M) (d : TangentSpace I x) :
    cov.derivFourTensor (g.conharmonicTensor cov) x d =
      cov.derivFourTensor (g.riemannTensor cov) x d -
        ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 2)⁻¹ • kulkarniNomizu
          (cov.derivBilinForm (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap) x d)
          (g x).toBilinForm := hcov.isMetricCompatible.derivFourTensor_conharmonicTensor x d
theorem IsLeviCivitaConnection.derivFourTensor_conharmonicTensor_apply
    (hcov : g.IsLeviCivitaConnection cov) (x : M) (d u v w z : TangentSpace I x) :
    cov.derivFourTensor (g.conharmonicTensor cov) x d u v w z =
      g x (cov.derivCurvatureTensor cov x d u v w) z -
        ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 2)⁻¹ *
          (cov.derivRicciTensor x u z d * g x v w + cov.derivRicciTensor x v w d * g x u z -
            cov.derivRicciTensor x u w d * g x v z - cov.derivRicciTensor x v z d * g x u w) :=
  hcov.isMetricCompatible.derivFourTensor_conharmonicTensor_apply x d u v w z

/-- **Covariant derivative of the lowered `(0, 4)` Weyl projective curvature tensor** for a
`g`-compatible connection:
`∇_d P(u, v, w, z) = g((∇_d R)(u, v) w, z) - (n - 1)⁻¹ ((∇_d Ric)(v, w) g(u, z) -
  (∇_d Ric)(u, w) g(v, z))`. -/
theorem IsMetricCompatible.derivFourTensor_projectiveTensor_apply
    (hcov : g.IsMetricCompatible cov) (x : M) (d u v w z : TangentSpace I x) :
    cov.derivFourTensor (g.projectiveTensor cov) x d u v w z =
      g x (cov.derivCurvatureTensor cov x d u v w) z - ((Module.finrank ℝ E : ℝ) - 1)⁻¹ *
        (cov.derivRicciTensor x v w d * g x u z - cov.derivRicciTensor x u w d * g x v z) := by
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ z
  have hmU := hU.mdifferentiableAt (by simp) (x := x)
  have hmV := hV.mdifferentiableAt (by simp) (x := x)
  have hmW := hW.mdifferentiableAt (by simp) (x := x)
  have hmZ := hZ.mdifferentiableAt (by simp) (x := x)
  have hR₁ := cov.mdifferentiableAt_ricciTensor_apply hmV hmW
  have hR₂ := cov.mdifferentiableAt_ricciTensor_apply hmU hmW
  have hg₁ := g.mdifferentiableAt_apply (by simp) hmU hmZ
  have hg₂ := g.mdifferentiableAt_apply (by simp) hmV hmZ
  rw [cov.derivFourTensor_apply
      (fun _ _ _ _ h₁ h₂ h₃ h₄ ↦ g.mdifferentiableAt_projectiveTensor_apply cov h₁ h₂ h₃ h₄)
      hmU hmV hmW hmZ d,
    hcov.apply_derivCurvatureTensor cov x d hU hV hW hZ,
    cov.derivRicciTensor_apply hmV hmW d, cov.derivRicciTensor_apply hmU hmW d,
    show (fun y ↦ g.projectiveTensor cov y (U y) (V y) (W y) (Z y)) =
      (fun y ↦ g.riemannTensor cov y (U y) (V y) (W y) (Z y)) -
        (fun _ ↦ ((Module.finrank ℝ E : ℝ) - 1)⁻¹) *
          ((fun y ↦ cov.ricciTensor y (V y) (W y)) * (fun y ↦ g y (U y) (Z y)) -
            (fun y ↦ cov.ricciTensor y (U y) (W y)) * (fun y ↦ g y (V y) (Z y))) from
      funext fun y ↦ by simp only [projectiveTensor_apply, Pi.sub_apply, Pi.mul_apply],
    mvfderiv_sub (g.mdifferentiableAt_riemannTensor_apply cov hmU hmV hmW hmZ)
      (mdifferentiableAt_const.mul ((hR₁.mul hg₁).sub (hR₂.mul hg₂))),
    mvfderiv_mul mdifferentiableAt_const ((hR₁.mul hg₁).sub (hR₂.mul hg₂)),
    mvfderiv_sub (hR₁.mul hg₁) (hR₂.mul hg₂), mvfderiv_mul hR₁ hg₁, mvfderiv_mul hR₂ hg₂]
  simp only [mvfderiv_const, _root_.sub_apply, _root_.add_apply, smul_apply, _root_.zero_apply,
    smul_eq_mul, Pi.sub_apply, Pi.mul_apply, hcov.mvfderiv_eq hmU hmZ d,
    hcov.mvfderiv_eq hmV hmZ d, projectiveTensor_apply, riemannTensor_apply]; ring
theorem IsLeviCivitaConnection.derivFourTensor_projectiveTensor_apply
    (hcov : g.IsLeviCivitaConnection cov) (x : M) (d u v w z : TangentSpace I x) :
    cov.derivFourTensor (g.projectiveTensor cov) x d u v w z =
      g x (cov.derivCurvatureTensor cov x d u v w) z - ((Module.finrank ℝ E : ℝ) - 1)⁻¹ *
        (cov.derivRicciTensor x v w d * g x u z - cov.derivRicciTensor x u w d * g x v z) :=
  hcov.isMetricCompatible.derivFourTensor_projectiveTensor_apply x d u v w z
end CurvatureDerivatives

/-! ### 5. Non-Vacuity Witnesses on `3`-Dimensional Minkowski Space -/

section MinkowskiRecurrentWitnesses
open TauCeti.Manifold

private lemma curvatureTensor_minkowskiMetric3 (x : EuclideanSpace ℝ (Fin 3)) :
    minkowskiMetric3.leviCivitaConnection.curvatureTensor x = 0 := by
  let cov₀ := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3))
  have hflat : minkowskiMetric3.IsLeviCivitaConnection cov₀ :=
    ⟨isMetricCompatible_iff_derivBilinearTensor_eq_zero.2
      ((isParallelBilin_iff_derivBilinearTensor_eq_zero _ _).1
        minkowskiMetric3_parallelBilin_witnesses.1),
      torsion_leviCivitaConnection_eq_zero _⟩
  have hlc := minkowskiMetric3.isLeviCivitaConnection_leviCivitaConnection
  rw [show minkowskiMetric3.leviCivitaConnection.curvatureTensor x = cov₀.curvatureTensor x from by
    ext u v w
    obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) ∞ u
    obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) ∞ v
    obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) ∞ w
    have hYZ := funext fun y ↦ hlc.uniqueness hflat (hZ.mdifferentiableAt (by simp)) (Y y)
    have hXZ := funext fun y ↦ hlc.uniqueness hflat (hZ.mdifferentiableAt (by simp)) (X y)
    rw [minkowskiMetric3.leviCivitaConnection.curvatureTensor_apply x hX hY hZ,
      cov₀.curvatureTensor_apply x hX hY hZ, curvatureOperator_apply, curvatureOperator_apply, hYZ,
      hXZ, hlc.uniqueness hflat ((cov₀.contMDiff_apply hY hZ).mdifferentiableAt (by simp)) (X x),
      hlc.uniqueness hflat ((cov₀.contMDiff_apply hX hZ).mdifferentiableAt (by simp)) (Y x),
      hlc.uniqueness hflat (hZ.mdifferentiableAt (by simp)) (VectorField.mlieBracket _ X Y x)]]
  exact curvatureTensor_leviCivitaConnection_model_space x

/-- On flat `3`-dimensional Minkowski space, `derivFourTensor` of `riemannTensor`, `weylTensor`,
`concircularTensor`, `conharmonicTensor`, and `projectiveTensor` all vanish identically. -/
theorem derivFourTensor_curvature_minkowskiMetric3 (x : EuclideanSpace ℝ (Fin 3))
    (d : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :
    minkowskiMetric3.leviCivitaConnection.derivFourTensor
        (minkowskiMetric3.riemannTensor minkowskiMetric3.leviCivitaConnection) x d = 0 ∧
      minkowskiMetric3.leviCivitaConnection.derivFourTensor
        (minkowskiMetric3.weylTensor minkowskiMetric3.leviCivitaConnection) x d = 0 ∧
      minkowskiMetric3.leviCivitaConnection.derivFourTensor
        (minkowskiMetric3.concircularTensor minkowskiMetric3.leviCivitaConnection) x d = 0 ∧
      minkowskiMetric3.leviCivitaConnection.derivFourTensor
        (minkowskiMetric3.conharmonicTensor minkowskiMetric3.leviCivitaConnection) x d = 0 ∧
      minkowskiMetric3.leviCivitaConnection.derivFourTensor
        (minkowskiMetric3.projectiveTensor minkowskiMetric3.leviCivitaConnection) x d = 0 := by
  have h0 {Z : (y : EuclideanSpace ℝ (Fin 3)) → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y →ₗ[ℝ] ℝ}
      (h : ∀ y, Z y = 0) : minkowskiMetric3.leviCivitaConnection.derivFourTensor Z x d = 0 := by
    rw [show Z = 0 from funext h, CovariantDerivative.derivFourTensor_zero]
  exact ⟨h0 fun y ↦ by ext; simp [curvatureTensor_minkowskiMetric3 y],
    h0 fun y ↦ minkowskiMetric3.weylTensor_eq_zero_of_curvatureTensor_eq_zero _ y
      (curvatureTensor_minkowskiMetric3 y),
    h0 concircularTensor_minkowskiMetric3, h0 conharmonicTensor_minkowskiMetric3,
    h0 projectiveTensor_minkowskiMetric3⟩

private lemma minkowskiMetric3_basis_eval (x : EuclideanSpace ℝ (Fin 3)) :
    let e₀ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x := EuclideanSpace.basisFun (Fin 3) ℝ 0
    let e₁ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x := EuclideanSpace.basisFun (Fin 3) ℝ 1
    minkowskiMetric3 x e₀ e₀ = 1 ∧ minkowskiMetric3 x e₁ e₁ = 1 ∧
      minkowskiMetric3 x e₀ e₁ = 0 ∧ minkowskiMetric3 x e₁ e₀ = 0 := by
  intro e₀ e₁
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [minkowskiMetric3_apply, minkowskiBilin3CLM_apply]; simp)

/-- Exponentially rescaled Kulkarni–Nomizu `(0, 4)` tensor `e^{x₀} (η ⊙ η)` on `3`-dimensional
Minkowski space: a nowhere-zero, genuinely non-parallel `(0, 4)` algebraic curvature tensor. -/
def minkowskiExpKulkarniTensor3 (x : EuclideanSpace ℝ (Fin 3)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x →ₗ[ℝ]
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x →ₗ[ℝ]
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x →ₗ[ℝ] ℝ :=
  Real.exp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) x) •
    kulkarniNomizu (minkowskiMetric3 x).toBilinForm (minkowskiMetric3 x).toBilinForm
theorem minkowskiExpKulkarniTensor3_def (x : EuclideanSpace ℝ (Fin 3)) :
    minkowskiExpKulkarniTensor3 x =
      Real.exp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) x) •
        kulkarniNomizu (minkowskiMetric3 x).toBilinForm (minkowskiMetric3 x).toBilinForm := by rfl

/-- `minkowskiExpKulkarniTensor3` is nowhere zero on `3`-dimensional Minkowski space. -/
theorem minkowskiExpKulkarniTensor3_ne_zero (x : EuclideanSpace ℝ (Fin 3)) :
    minkowskiExpKulkarniTensor3 x ≠ 0 := by
  intro h0
  let e₀ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x := EuclideanSpace.basisFun (Fin 3) ℝ 0
  let e₁ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x := EuclideanSpace.basisFun (Fin 3) ℝ 1
  have ⟨h00, h11, h01, h10⟩ := minkowskiMetric3_basis_eval x
  have hev : minkowskiExpKulkarniTensor3 x e₀ e₁ e₁ e₀ = 0 := by simp [h0]
  rw [minkowskiExpKulkarniTensor3_def, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, kulkarniNomizu_apply] at hev
  dsimp only [ContinuousLinearMap.toBilinForm_apply] at hev; rw [h00, h11, h01, h10] at hev
  linarith [Real.exp_pos (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) x)]

private lemma derivFourTensor_smul_kulkarni_minkowskiMetric3
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} {x : EuclideanSpace ℝ (Fin 3)} (hf : MDiffAt f x)
    (d : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :
    minkowskiMetric3.leviCivitaConnection.derivFourTensor
        (fun y ↦ f y • kulkarniNomizu (minkowskiMetric3 y).toBilinForm
          (minkowskiMetric3 y).toBilinForm) x d =
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) f x d •
        kulkarniNomizu (minkowskiMetric3 x).toBilinForm (minkowskiMetric3 x).toBilinForm := by
  have hg : ∀ ⦃σ τ : Π y : EuclideanSpace ℝ (Fin 3),
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y⦄,
      MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ (minkowskiMetric3 y).toBilinForm (σ y) (τ y)) x :=
    fun _ _ h₁ h₂ ↦ minkowskiMetric3.mdifferentiableAt_apply (by simp) h₁ h₂
  have hk := CovariantDerivative.mdifferentiableAt_kulkarniNomizu_apply hg hg
  have hzero := IsMetricCompatible.derivFourTensor_kulkarniNomizu_self_eq_zero
    minkowskiMetric3.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible x d
  ext u₁ u₂ u₃ u₄
  exact Eq.trans (congrArg (fun L ↦ L u₁ u₂ u₃ u₄)
    (minkowskiMetric3.leviCivitaConnection.derivFourTensor_smul_fun hf hk d)) (by simp [hzero])

/-- `minkowskiExpKulkarniTensor3` is genuinely Ruse–Walker recurrent (`IsRecurrent04With`) for the
Levi-Civita connection of `minkowskiMetric3` with the nonzero `1`-form `dx⁰`, and has nonzero
covariant derivative at every point. -/
theorem isRecurrent04With_minkowskiExpKulkarniTensor3 :
    minkowskiMetric3.leviCivitaConnection.IsRecurrent04With minkowskiExpKulkarniTensor3
      (fun y ↦ (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) y).toLinearMap) ∧
    ∀ x : EuclideanSpace ℝ (Fin 3),
      minkowskiMetric3.leviCivitaConnection.derivFourTensor minkowskiExpKulkarniTensor3 x
        (EuclideanSpace.basisFun (Fin 3) ℝ 0) ≠ 0 := by
  let p₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
  have hrec : minkowskiMetric3.leviCivitaConnection.IsRecurrent04With minkowskiExpKulkarniTensor3
      (fun y ↦ (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p₀ y).toLinearMap) := by
    intro x d
    have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (p₀ y))
        (Real.exp (p₀ x) • p₀) x :=
      (Real.hasDerivAt_exp (p₀ x)).comp_hasFDerivAt x p₀.hasFDerivAt
    have hmv : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun y ↦ Real.exp (p₀ y)) x d =
        mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p₀ x d * Real.exp (p₀ x) := by
      rw [mvfderiv_eq_fderiv, mvfderiv_eq_fderiv, p₀.hasFDerivAt.fderiv, hfd.fderiv]
      change (Real.exp (p₀ x) • p₀) (NormedSpace.fromTangentSpace x d) = _; simp [mul_comm]
    ext u₁ u₂ u₃ u₄; rw [funext minkowskiExpKulkarniTensor3_def]
    exact Eq.trans (congrArg (fun L ↦ L u₁ u₂ u₃ u₄)
      (derivFourTensor_smul_kulkarni_minkowskiMetric3 hfd.differentiableAt.mdifferentiableAt d))
      (by simp only [hmv, LinearMap.smul_apply, smul_eq_mul, ContinuousLinearMap.coe_coe]; ring)
  refine ⟨hrec, fun x h0 ↦ minkowskiExpKulkarniTensor3_ne_zero x ?_⟩
  let e₀ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x := EuclideanSpace.basisFun (Fin 3) ℝ 0
  have heq := hrec x e₀
  have hp : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p₀ x e₀ = 1 := by
    rw [mvfderiv_eq_fderiv, p₀.hasFDerivAt.fderiv]
    change p₀ (EuclideanSpace.basisFun (Fin 3) ℝ 0) = 1; simp [p₀, EuclideanSpace.proj]
  rw [h0] at heq
  change 0 = mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p₀ x e₀ • minkowskiExpKulkarniTensor3 x at heq
  rw [hp, one_smul] at heq; exact heq.symm

/-- Nonzero algebraic Venzi `(0, 4)` curvature tensor `(α₀ ⊗ α₀) ⊙ (α₁ ⊗ α₁)` built from the
`minkowskiMetric3`-dual `1`-forms `α₀ = η(e₀, ·)` and `α₁ = η(e₁, ·)`. -/
def minkowskiVenziTensor3 (x : EuclideanSpace ℝ (Fin 3)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x →ₗ[ℝ]
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x →ₗ[ℝ]
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x →ₗ[ℝ] ℝ :=
  let α₀ := (minkowskiMetric3 x (EuclideanSpace.basisFun (Fin 3) ℝ 0)).toLinearMap
  let α₁ := (minkowskiMetric3 x (EuclideanSpace.basisFun (Fin 3) ℝ 1)).toLinearMap
  kulkarniNomizu (α₀.smulRight α₀) (α₁.smulRight α₁)
theorem minkowskiVenziTensor3_def (x : EuclideanSpace ℝ (Fin 3)) :
    minkowskiVenziTensor3 x =
      kulkarniNomizu
        (((minkowskiMetric3 x (EuclideanSpace.basisFun (Fin 3) ℝ 0)).toLinearMap).smulRight
          (minkowskiMetric3 x (EuclideanSpace.basisFun (Fin 3) ℝ 0)).toLinearMap)
        (((minkowskiMetric3 x (EuclideanSpace.basisFun (Fin 3) ℝ 1)).toLinearMap).smulRight
          (minkowskiMetric3 x (EuclideanSpace.basisFun (Fin 3) ℝ 1)).toLinearMap) := by rfl

/-- `minkowskiVenziTensor3` is nowhere zero and satisfies `IsVenziSpace04With` with
`σ = η(e₀, ·)`. -/
theorem isVenziSpace04With_minkowskiVenziTensor3 :
    (∀ x : EuclideanSpace ℝ (Fin 3), minkowskiVenziTensor3 x ≠ 0) ∧
    IsVenziSpace04With minkowskiVenziTensor3
      (fun x ↦ (minkowskiMetric3 x (EuclideanSpace.basisFun (Fin 3) ℝ 0)).toLinearMap) := by
  refine ⟨fun x h0 ↦ ?_, isVenziSpace04With_kulkarniNomizu_smulRight ⟨0, fun hσ ↦ ?_⟩⟩
  · let e₀ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x := EuclideanSpace.basisFun (Fin 3) ℝ 0
    let e₁ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x := EuclideanSpace.basisFun (Fin 3) ℝ 1
    have ⟨h00, h11, h01, h10⟩ := minkowskiMetric3_basis_eval x
    have hev : minkowskiVenziTensor3 x e₀ e₁ e₀ e₁ = 0 := by simp [h0]
    rw [minkowskiVenziTensor3_def, kulkarniNomizu_apply] at hev
    simp only [LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul,
      ContinuousLinearMap.coe_coe] at hev
    change (_ * _) * (_ * _) + (_ * _) * (_ * _) - (_ * _) * (_ * _) - (_ * _) * (_ * _) = 0 at hev
    rw [h00, h11, h01, h10] at hev; norm_num at hev
  · have hev := congrArg (fun L ↦ L (EuclideanSpace.basisFun (Fin 3) ℝ 0)) hσ
    change minkowskiMetric3 0 (EuclideanSpace.basisFun (Fin 3) ℝ 0) _ = 0 at hev
    rw [(minkowskiMetric3_basis_eval 0).1] at hev; norm_num at hev

end MinkowskiRecurrentWitnesses
end TauCeti.Manifold.ContMDiffNondegenerateMetric
