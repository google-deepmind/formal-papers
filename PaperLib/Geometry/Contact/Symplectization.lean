/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Geometry.Contact.Reeb
public import TauCeti.Geometry.Contact.Symplectization.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Basic

import TauCeti.Geometry.Contact.Flat
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.Translate

/-!
# Contact Symplectizations, Vector Fields, and Symplectic Two-Forms

Smooth manifold calculus on the symplectization $\mathbb{R} \times M$ of a manifold $M$ equipped
with a one-form $\alpha \in \Omega^1(M)$:

1. **Symplectization Liouville field** (`ContactGeometry.symplectizationLiouvilleField`): the
   vertical translation generator $\partial_r = (1, 0)$ on $\mathbb{R} \times M$, nowhere vanishing
   and smooth.
2. **Extended Reeb vector field and symplectization two-form**
   (`TauCeti.SmoothForm.symplectizationReebField`, `TauCeti.SmoothForm.symplectizationForm`):
   $R = (0, R_\alpha)$ and $\omega_\alpha = d(e^r \alpha)$, with smoothness, equivalence between
   $\omega_\alpha$ being symplectic and $\alpha$ being a contact form, $\mathbb{R}$-translation
   scaling $\tau_c^* \omega_\alpha = e^c \omega_\alpha$, and exact contraction identities with
   $\partial_r$ and $R$.

## Main declarations

- `ContactGeometry.symplectizationLiouvilleField`,
  `ContactGeometry.symplectizationLiouvilleField_fst`,
  `ContactGeometry.symplectizationLiouvilleField_snd`,
  `ContactGeometry.symplectizationLiouvilleField_ne_zero`,
  `ContactGeometry.mfderiv_symplectizationTranslation_fst`,
  `ContactGeometry.mfderiv_symplectizationTranslation_snd`,
  `ContactGeometry.contMDiff_symplectizationLiouvilleField`.
- `TauCeti.SmoothForm.symplectizationReebField`, `TauCeti.SmoothForm.symplectizationForm`,
  `TauCeti.SmoothForm.IsContactForm.contMDiff_symplectizationReebField`,
  `TauCeti.SmoothForm.isSymplectic_symplectizationForm_iff`,
  `TauCeti.SmoothForm.IsContactForm.isSymplectic_symplectizationForm`,
  `TauCeti.SmoothForm.IsContactForm.isNondegenerate_symplectizationForm`,
  `TauCeti.SmoothForm.eval₂_symplectizationForm_liouville_left`,
  `TauCeti.SmoothForm.eval₂_symplectizationForm_liouville_right`,
  `TauCeti.SmoothForm.IsContactForm.eval₂_symplectizationForm_reeb_right`,
  `TauCeti.SmoothForm.IsContactForm.eval₂_symplectizationForm_reeb_left`,
  `TauCeti.SmoothForm.eval₂_symplectizationForm_translation`.

## References

* Urs Frauenfelder, *V-shaped action functional with delay*, arXiv:2206.06735 (2022) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Manifold Module TauCeti
open scoped ContDiff Manifold

namespace ContactGeometry

section Fields

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- The **symplectization Liouville vector field** $\partial_r = (1, 0)$ on $\mathbb{R} \times M$.
-/
def symplectizationLiouvilleField (p : ℝ × M) : TangentSpace (𝓘(ℝ).prod I) p :=
  Manifold.prodVectorField (constVectorField (1 : ℝ)) (0 : (x : M) → TangentSpace I x) p

/-- Definitional unfolding of `symplectizationLiouvilleField`. -/
theorem symplectizationLiouvilleField_def (p : ℝ × M) :
    symplectizationLiouvilleField (I := I) p =
      Manifold.prodVectorField (constVectorField (1 : ℝ)) (0 : (x : M) → TangentSpace I x) p :=
  (rfl)

/-- Under `Manifold.tangentSpaceProdEquiv`, `symplectizationLiouvilleField` equals `(1, 0)`. Not
`@[simp]` because `Manifold.tangentSpaceProdEquiv_apply` simplifies the LHS. -/
@[grind =]
theorem tangentSpaceProdEquiv_symplectizationLiouvilleField (p : ℝ × M) :
    Manifold.tangentSpaceProdEquiv p (symplectizationLiouvilleField (I := I) p) =
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1).symm 1, (0 : TangentSpace I p.2)) := by
  rw [symplectizationLiouvilleField_def, Manifold.tangentSpaceProdEquiv_prodVectorField,
    constVectorField_apply, Pi.zero_apply]

/-- The $\mathbb{R}$-component of `symplectizationLiouvilleField` is $1$. -/
@[simp, grind =]
theorem symplectizationLiouvilleField_fst (p : ℝ × M) :
    (symplectizationLiouvilleField (I := I) p).1 =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1).symm 1 := by
  rw [symplectizationLiouvilleField_def, Manifold.prodVectorField_fst, constVectorField_apply]

/-- The $M$-component of `symplectizationLiouvilleField` is $0$. -/
@[simp, grind =]
theorem symplectizationLiouvilleField_snd (p : ℝ × M) :
    (symplectizationLiouvilleField (I := I) p).2 = (0 : TangentSpace I p.2) := by
  rw [symplectizationLiouvilleField_def, Manifold.prodVectorField_snd, Pi.zero_apply]

/-- The symplectization Liouville field vanishes nowhere. -/
theorem symplectizationLiouvilleField_ne_zero (p : ℝ × M) :
    symplectizationLiouvilleField (I := I) p ≠ 0 := fun h0 ↦ by
  have h1 : NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1
      (Manifold.tangentSpaceProdEquiv p (symplectizationLiouvilleField (I := I) p)).1 = 1 := by
    simp
  rw [h0, map_zero, Prod.fst_zero, map_zero] at h1
  exact zero_ne_one h1

/-- First-component differential of vertical translation `(r, x) ↦ (r + c, x)`. -/
theorem mfderiv_symplectizationTranslation_fst (c : ℝ) (p : ℝ × M)
    (v : TangentSpace (𝓘(ℝ).prod I) p) :
    NormedSpace.fromTangentSpace (p.1 + c)
        (Manifold.tangentSpaceProdEquiv (p.1 + c, p.2)
          (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (Prod.map (fun t : ℝ ↦ t + c) id) p v)).1 =
      NormedSpace.fromTangentSpace p.1 (Manifold.tangentSpaceProdEquiv p v).1 := by
  have hf : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ ↦ t + c) p.1 :=
    (differentiableAt_id.add_const c).mdifferentiableAt
  conv_lhs =>
    rw [← (Manifold.tangentSpaceProdEquiv p).symm_apply_apply v,
      Manifold.mfderiv_prodMap_apply hf mdifferentiableAt_id]
  simp only [id_eq, ContinuousLinearEquiv.apply_symm_apply]
  have hadd : mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ ↦ t + c) p.1 =
      (NormedSpace.fromTangentSpace (p.1 + c)).symm.toContinuousLinearMap ∘L
        (NormedSpace.fromTangentSpace p.1).toContinuousLinearMap :=
    ContinuousLinearMap.ext fun _ ↦ by rw [mfderiv_eq_fderiv, fderiv_add_const, fderiv_fun_id]; rfl
  rw [hadd]; rfl

/-- Second-component differential of vertical translation `(r, x) ↦ (r + c, x)`. -/
theorem mfderiv_symplectizationTranslation_snd (c : ℝ) (p : ℝ × M)
    (v : TangentSpace (𝓘(ℝ).prod I) p) :
    (Manifold.tangentSpaceProdEquiv (p.1 + c, p.2)
        (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (Prod.map (fun t : ℝ ↦ t + c) id) p v)).2 =
      (Manifold.tangentSpaceProdEquiv p v).2 := by
  have hf : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ ↦ t + c) p.1 :=
    (differentiableAt_id.add_const c).mdifferentiableAt
  conv_lhs =>
    rw [← (Manifold.tangentSpaceProdEquiv p).symm_apply_apply v,
      Manifold.mfderiv_prodMap_apply hf mdifferentiableAt_id]
  simp only [id_eq, ContinuousLinearEquiv.apply_symm_apply, mfderiv_id,
    ContinuousLinearMap.id_apply]

/-- The symplectization Liouville field $\partial_r = (1, 0)$ is smooth on $\mathbb{R} \times M$. -/
theorem contMDiff_symplectizationLiouvilleField [IsManifold I 1 M] :
    ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I).tangent ∞
      (T% (symplectizationLiouvilleField (I := I) (M := M))) :=
  Manifold.contMDiff_prodVectorField (contMDiff_constVectorField 1)
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace I))

end Fields

end ContactGeometry

namespace TauCeti.SmoothForm

section ContactFields

open ContactGeometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The **extended Reeb vector field** $R = (0, R_\alpha)$ on $\mathbb{R} \times M$. -/
def symplectizationReebField (α : SmoothForm I M ℝ 1) (p : ℝ × M) :
    TangentSpace (𝓘(ℝ).prod I) p :=
  Manifold.prodVectorField (0 : (t : ℝ) → TangentSpace 𝓘(ℝ) t) α.reebVectorField p

/-- Definitional unfolding of `symplectizationReebField`. -/
theorem symplectizationReebField_def (α : SmoothForm I M ℝ 1) (p : ℝ × M) :
    symplectizationReebField α p =
      Manifold.prodVectorField (0 : (t : ℝ) → TangentSpace 𝓘(ℝ) t) α.reebVectorField p :=
  (rfl)

/-- Under `Manifold.tangentSpaceProdEquiv`, `symplectizationReebField α` equals `(0, R_\alpha)`.
Not `@[simp]` because `Manifold.tangentSpaceProdEquiv_apply` simplifies the LHS. -/
@[grind =]
theorem tangentSpaceProdEquiv_symplectizationReebField (α : SmoothForm I M ℝ 1) (p : ℝ × M) :
    Manifold.tangentSpaceProdEquiv p (symplectizationReebField α p) =
      ((0 : TangentSpace 𝓘(ℝ) p.1), α.reebVectorField p.2) := by
  rw [symplectizationReebField_def, Manifold.tangentSpaceProdEquiv_prodVectorField, Pi.zero_apply]

/-- The $\mathbb{R}$-component of `symplectizationReebField α` is $0$. -/
@[simp, grind =]
theorem symplectizationReebField_fst (α : SmoothForm I M ℝ 1) (p : ℝ × M) :
    (symplectizationReebField α p).1 = (0 : TangentSpace 𝓘(ℝ) p.1) := by
  rw [symplectizationReebField_def, Manifold.prodVectorField_fst, Pi.zero_apply]

/-- The $M$-component of `symplectizationReebField α` is `α.reebVectorField p.2`. -/
@[simp, grind =]
theorem symplectizationReebField_snd (α : SmoothForm I M ℝ 1) (p : ℝ × M) :
    (symplectizationReebField α p).2 = α.reebVectorField p.2 := by
  rw [symplectizationReebField_def, Manifold.prodVectorField_snd]

/-- When $M$ is finite-dimensional and $\alpha$ is contact, `symplectizationReebField α` is smooth.
-/
theorem IsContactForm.contMDiff_symplectizationReebField [FiniteDimensional ℝ E]
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm) :
    ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I).tangent ∞ (T% (symplectizationReebField α)) :=
  Manifold.contMDiff_prodVectorField (Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ)))
    hα.contMDiff_reebVectorField

/-- The **symplectization two-form** $\omega = d(e^r \alpha)$ on $\mathbb{R} \times M$. -/
def symplectizationForm (α : SmoothForm I M ℝ 1) : SmoothTwoForm (𝓘(ℝ).prod I) (ℝ × M) :=
  mextDerivₗ (𝓘(ℝ).prod I) 1 α.symplectization

/-- Definitional unfolding of `symplectizationForm`. -/
theorem symplectizationForm_def (α : SmoothForm I M ℝ 1) :
    symplectizationForm α = mextDerivₗ (𝓘(ℝ).prod I) 1 α.symplectization :=
  (rfl)

/-- Pointwise evaluation formula for `symplectizationForm α = d(e^r α)`. -/
theorem eval₂_symplectizationForm_apply (α : SmoothForm I M ℝ 1) (p : ℝ × M)
    (v w : TangentSpace (𝓘(ℝ).prod I) p) :
    (symplectizationForm α).eval₂ p v w =
      Real.exp p.1 *
        (NormedSpace.fromTangentSpace p.1 (Manifold.tangentSpaceProdEquiv p v).1 *
            α.val p.2 ![(Manifold.tangentSpaceProdEquiv p w).2] -
          NormedSpace.fromTangentSpace p.1 (Manifold.tangentSpaceProdEquiv p w).1 *
            α.val p.2 ![(Manifold.tangentSpaceProdEquiv p v).2] +
          (mextDerivₗ I 1 α).eval₂ p.2 (Manifold.tangentSpaceProdEquiv p v).2
            (Manifold.tangentSpaceProdEquiv p w).2) := by
  rw [symplectizationForm_def, eval₂_mextDerivₗ_symplectization]

/-- `symplectizationForm α` is symplectic if and only if $\alpha$ is a contact form. -/
theorem isSymplectic_symplectizationForm_iff {α : SmoothForm I M ℝ 1} :
    (symplectizationForm α).IsSymplectic ↔ α.IsContactForm :=
  isSymplectic_mextDerivₗ_symplectization_iff

/-- For a contact form $\alpha$, `symplectizationForm α = d(e^r \alpha)` is symplectic. -/
theorem IsContactForm.isSymplectic_symplectizationForm {α : SmoothForm I M ℝ 1}
    (hα : α.IsContactForm) : (symplectizationForm α).IsSymplectic :=
  hα.isSymplectic_mextDerivₗ_symplectization

/-- For a contact form $\alpha$, `symplectizationForm α` is fiberwise nondegenerate. -/
theorem IsContactForm.isNondegenerate_symplectizationForm {α : SmoothForm I M ℝ 1}
    (hα : α.IsContactForm) : (symplectizationForm α).IsNondegenerate :=
  hα.isSymplectic_symplectizationForm.isNondegenerate

/-- Contracting `symplectizationForm α` with `symplectizationLiouvilleField` on the left gives
$e^r \alpha(w_2)$. -/
theorem eval₂_symplectizationForm_liouville_left (α : SmoothForm I M ℝ 1) (p : ℝ × M)
    (w : TangentSpace (𝓘(ℝ).prod I) p) :
    (symplectizationForm α).eval₂ p (symplectizationLiouvilleField p) w =
      Real.exp p.1 * α.val p.2 ![(Manifold.tangentSpaceProdEquiv p w).2] := by
  have hα0 : α.val p.2 ![(0 : TangentSpace I p.2)] = 0 := (α.val p.2).map_coord_zero 0 rfl
  rw [eval₂_symplectizationForm_apply, tangentSpaceProdEquiv_symplectizationLiouvilleField,
    ContinuousLinearEquiv.apply_symm_apply, hα0, SmoothBundleForm.eval₂_zero_left]
  simp

/-- Contracting `symplectizationForm α` with `symplectizationLiouvilleField` on the right gives
$-e^r \alpha(v_2)$. -/
theorem eval₂_symplectizationForm_liouville_right (α : SmoothForm I M ℝ 1) (p : ℝ × M)
    (v : TangentSpace (𝓘(ℝ).prod I) p) :
    (symplectizationForm α).eval₂ p v (symplectizationLiouvilleField p) =
      -(Real.exp p.1 * α.val p.2 ![(Manifold.tangentSpaceProdEquiv p v).2]) := by
  rw [SmoothBundleForm.eval₂_swap, eval₂_symplectizationForm_liouville_left]

/-- Contracting `symplectizationForm α` with `symplectizationReebField α` on the right gives
$e^r v_1$. -/
theorem IsContactForm.eval₂_symplectizationForm_reeb_right [FiniteDimensional ℝ E]
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm) (p : ℝ × M)
    (v : TangentSpace (𝓘(ℝ).prod I) p) :
    (symplectizationForm α).eval₂ p v (symplectizationReebField α p) =
      Real.exp p.1 * NormedSpace.fromTangentSpace p.1 (Manifold.tangentSpaceProdEquiv p v).1 := by
  rw [eval₂_symplectizationForm_apply, tangentSpaceProdEquiv_symplectizationReebField]
  have hd : (mextDerivₗ I 1 α).eval₂ p.2 (Manifold.tangentSpaceProdEquiv p v).2
      (α.reebVectorField p.2) = 0 := by
    rw [SmoothBundleForm.eval₂_apply, mextDerivₗ_apply]
    exact hα.mextDeriv_reebVectorField_right _ _
  rw [hd, hα.apply_reebVectorField, map_zero]; ring

/-- Contracting `symplectizationForm α` with `symplectizationReebField α` on the left gives
$-e^r w_1$. -/
theorem IsContactForm.eval₂_symplectizationForm_reeb_left [FiniteDimensional ℝ E]
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm) (p : ℝ × M)
    (w : TangentSpace (𝓘(ℝ).prod I) p) :
    (symplectizationForm α).eval₂ p (symplectizationReebField α p) w =
      -(Real.exp p.1 *
        NormedSpace.fromTangentSpace p.1 (Manifold.tangentSpaceProdEquiv p w).1) := by
  rw [SmoothBundleForm.eval₂_swap, hα.eval₂_symplectizationForm_reeb_right]

/-- Translating $(r, x) \mapsto (r + c, x)$ scales `symplectizationForm α` by $e^c$. -/
theorem eval₂_symplectizationForm_translation (α : SmoothForm I M ℝ 1) (c : ℝ) (p : ℝ × M)
    (v w : TangentSpace (𝓘(ℝ).prod I) p) :
    (symplectizationForm α).eval₂ (p.1 + c, p.2)
        (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (Prod.map (fun t : ℝ ↦ t + c) id) p v)
        (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (Prod.map (fun t : ℝ ↦ t + c) id) p w) =
      Real.exp c * (symplectizationForm α).eval₂ p v w := by
  rw [eval₂_symplectizationForm_apply, eval₂_symplectizationForm_apply,
    mfderiv_symplectizationTranslation_fst, mfderiv_symplectizationTranslation_fst,
    mfderiv_symplectizationTranslation_snd, mfderiv_symplectizationTranslation_snd,
    Real.exp_add]
  ring

end ContactFields

end TauCeti.SmoothForm
