/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.PseudoRiemannian.Conformal.ConformalChange
public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ExteriorDerivative

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AddOneForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical

import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Endomorphism
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Conformal Rescaling, Conformal Twists, and Skew-Ricci Curvature for Nondegenerate Metrics

This module develops conformal and Weyl geometry for smooth symmetric nondegenerate metrics
`g : ContMDiffNondegenerateMetric (I := I) (M := M)` of arbitrary signature without
`[RiemannianBundle]`. Built on `PaperLib.Geometry.PseudoRiemannian.Conformal.ConformalChange`
(which defines arbitrary-sign `rescale` and `conformalTransitionTensor`), it provides the
`conformalTwistForm` and `rescaleConnectionTensor` abbreviations and lemmas, the transformation law
of Levi-Civita connections under conformal change, the induced covariant derivative of 1-forms under
scalar rescaling and conformal twists, the exact skew-symmetric part of the Ricci tensor of a
conformally twisted connection in terms of `dα`, and concrete Minkowski 3-space witnesses under
standard Lean axioms.

## Main declarations

- `TauCeti.Manifold.ContMDiffNondegenerateMetric.conformalTwistForm`, `conformalTwistForm_def`,
  `conformalTwistForm_apply`, `conformalTwistForm_comm`, `apply_conformalTwistForm`,
  `conformalTwistForm_zero`, `conformalTwistForm_add`, `conformalTwistForm_smul`,
  `conformalTwistForm_rescale`, `contMDiff_conformalTwistForm_apply`,
  `contMDiff_conformalTwistForm`: symmetric conformal twist `(1,2)`-tensor (abbreviating
  `conformalTransitionTensor`).
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.rescaleConnectionTensor`,
  `rescaleConnectionTensor_def`, `rescaleConnectionTensor_apply`,
  `rescaleConnectionTensor_comm`, `apply_rescaleConnectionTensor`,
  `rescaleConnectionTensor_exp_two_mul`, `contMDiff_rescaleConnectionTensor_apply`:
  conformal difference tensor `(2 f)⁻¹ conformalTwistForm g (df)` of Levi-Civita connections.
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsLeviCivitaConnection.rescale`,
  `IsLeviCivitaConnection.rescale_exp`, `leviCivitaConnection_rescale_apply`,
  `leviCivitaConnection_rescale_exp_apply`: Levi-Civita connection under conformal rescaling.
- `PseudoRiemannian.contMDiffCovariantDerivative_addOneForm_conformalTwistForm`: smoothness of
  `cov.addOneForm` by a conformal twist form.
- `PseudoRiemannian.hom_trivial_smul_apply`, `hom_addOneForm_trivial_apply`,
  `hom_addOneForm_conformalTwistForm_apply`: Leibniz rule and transformation of 1-forms under
  endomorphism shifts and conformal twists.
- `PseudoRiemannian.trace_conformalTwistForm`,
  `ricciTensor_addOneForm_conformalTwistForm_sub`,
  `isLeviCivitaConnection_ricciTensor_addOneForm_conformalTwistForm_sub`,
  `isLeviCivitaConnection_ricciTensor_addOneForm_conformalTwistForm_sub_neg`,
  `isLeviCivitaConnection_ricciTensor_addOneForm_conformalTwistForm_half_sub`: trace of the
  conformal twist and skew-symmetric part of the twisted Ricci tensor.
- `PseudoRiemannian.isMetricCompatible_minkowskiMetric3_flat`,
  `isLeviCivitaConnection_minkowskiMetric3_flat`,
  `minkowskiMetric3_ricciTensor_skew_witness`: non-degenerate Minkowski 3-space witnesses.

## References

* Sjors Heefer, *Berwald m-Kropina spaces of arbitrary signature: Metrizability and
  Ricci-flatness*, arXiv:2407.00094 (2024) (source licensed under CC BY 4.0).
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold
open scoped ContDiff Manifold Topology

noncomputable section

private lemma mvfderiv_exp_const_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {ψ : M → ℝ} {x : M} (hψ : MDiffAt ψ x) (r : ℝ) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ Real.exp (r * ψ y)) x u =
      r * Real.exp (r * ψ x) * mvfderiv I ψ x u := by
  have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (r * t)) (Real.exp (r * ψ x) * r) (ψ x) := by
    simpa using ((hasDerivAt_id (ψ x)).const_mul r).exp
  have hm := TauCeti.mvfderiv_comp_apply_of_differentiableAt
    (φ := fun t : ℝ ↦ Real.exp (r * t)) hd.differentiableAt hψ u
  change mvfderiv I ((fun t : ℝ ↦ Real.exp (r * t)) ∘ ψ) x u = _
  rw [hm, hd.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  ring

/-! ### 1. Conformal Twist Tensor and Levi-Civita Connection -/

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

section ConformalTwist

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The **conformal twist `(1,2)`-tensor** of a nondegenerate metric `g` and a 1-form `α`,
defined as `g.conformalTransitionTensor α x`. -/
@[expose] def conformalTwistForm (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (α : (x : M) → TangentSpace I x →L[ℝ] ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  g.conformalTransitionTensor α x

/-- Unfolding identity for `conformalTwistForm`. -/
theorem conformalTwistForm_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (α : (x : M) → TangentSpace I x →L[ℝ] ℝ) (x : M) (v : TangentSpace I x) :
    g.conformalTwistForm α x v =
      (α x).smulRight v + α x v • ContinuousLinearMap.id ℝ (TangentSpace I x) -
        (g x v).smulRight (g.sharp x (α x)) := by
  ext w; dsimp only [conformalTwistForm]; simp [conformalTransitionTensor_apply]

@[simp, grind =]
theorem conformalTwistForm_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (α : (x : M) → TangentSpace I x →L[ℝ] ℝ) (x : M) (v w : TangentSpace I x) :
    g.conformalTwistForm α x v w =
      α x w • v + α x v • w - g x v w • g.sharp x (α x) :=
  g.conformalTransitionTensor_apply α x v w

/-- The conformal twist form is symmetric in its two tangent arguments. -/
theorem conformalTwistForm_comm (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (α : (x : M) → TangentSpace I x →L[ℝ] ℝ) (x : M) (v w : TangentSpace I x) :
    g.conformalTwistForm α x v w = g.conformalTwistForm α x w v :=
  g.conformalTransitionTensor_comm α x v w

/-- Pairing the conformal twist form against a third tangent vector `z`. -/
theorem apply_conformalTwistForm (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (α : (x : M) → TangentSpace I x →L[ℝ] ℝ) (x : M) (v w z : TangentSpace I x) :
    g x (g.conformalTwistForm α x v w) z =
      α x w * g x v z + α x v * g x w z - α x z * g x v w := by
  dsimp only [conformalTwistForm]
  rw [g.apply_conformalTransitionTensor α x v w z]; ring

@[simp]
theorem conformalTwistForm_zero (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    g.conformalTwistForm (fun _ ↦ 0) x = 0 :=
  g.conformalTransitionTensor_zero x

/-- Additivity of the conformal twist form in the 1-form `α`. -/
theorem conformalTwistForm_add (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (α₁ α₂ : (x : M) → TangentSpace I x →L[ℝ] ℝ) (x : M) :
    g.conformalTwistForm (α₁ + α₂) x =
      g.conformalTwistForm α₁ x + g.conformalTwistForm α₂ x :=
  g.conformalTransitionTensor_add α₁ α₂ x

/-- Scalar homogeneity of the conformal twist form in the 1-form `α`. -/
theorem conformalTwistForm_smul (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (s : M → ℝ) (α : (x : M) → TangentSpace I x →L[ℝ] ℝ) (x : M) :
    g.conformalTwistForm (s • α) x = s x • g.conformalTwistForm α x :=
  g.conformalTransitionTensor_smul s α x

/-- **Conformal invariance of `conformalTwistForm`**: rescaling `g` by a nowhere-vanishing smooth
function `f` leaves `conformalTwistForm` unchanged. -/
@[simp]
theorem conformalTwistForm_rescale (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf₀ : ∀ x, f x ≠ 0)
    (α : (x : M) → TangentSpace I x →L[ℝ] ℝ) (x : M) :
    (g.rescale f hf hf₀).conformalTwistForm α x = g.conformalTwistForm α x :=
  g.conformalTransitionTensor_rescale f hf hf₀ α x

/-- Evaluating `g.conformalTwistForm α` on `C^n` vector fields yields a `C^n` vector field
whenever `α` is a `C^n` 1-form (`n ≤ ∞`). -/
theorem contMDiff_conformalTwistForm_apply {n : ℕ∞ω} (hn : n ≤ ∞)
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {α : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hα : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) n
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) y (α y)))
    {Y Z : Π x : M, TangentSpace I x} (hY : CMDiff n (T% Y)) (hZ : CMDiff n (T% Z)) :
    CMDiff n (T% (fun y ↦ g.conformalTwistForm α y (Y y) (Z y))) :=
  g.contMDiff_conformalTransitionTensor_apply_of_le hn hα hY hZ

/-- For a smooth 1-form `α` on a Hausdorff smooth manifold, `y ↦ g.conformalTwistForm α y` is a
smooth section of `Hom(TM, Hom(TM, TM))`. -/
theorem contMDiff_conformalTwistForm [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {α : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hα : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) y (α y))) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E)
        (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] TangentSpace I z)
        y (g.conformalTwistForm α y)) :=
  g.contMDiff_conformalTransitionTensor hα

end ConformalTwist

section ConformalConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The **conformal connection tensor** of a smooth nondegenerate metric `g` and scalar function
`f : M → ℝ`, given by `(2 f x)⁻¹ • g.conformalTransitionTensor (mvfderiv I f) x`. -/
@[expose] def rescaleConnectionTensor (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (f : M → ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  (2 * f x)⁻¹ • g.conformalTransitionTensor (mvfderiv I f) x

/-- Unfolding identity for `rescaleConnectionTensor`. -/
theorem rescaleConnectionTensor_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (f : M → ℝ) (x : M) :
    g.rescaleConnectionTensor f x =
      (2 * f x)⁻¹ • g.conformalTwistForm (mvfderiv I f) x := by rfl

@[simp, grind =]
theorem rescaleConnectionTensor_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (f : M → ℝ) (x : M) (v w : TangentSpace I x) :
    g.rescaleConnectionTensor f x v w =
      (2 * f x)⁻¹ • (mvfderiv I f x w • v + mvfderiv I f x v • w -
        g x v w • g.sharp x (mvfderiv I f x)) := by
  simp [rescaleConnectionTensor]

/-- Symmetry of the conformal connection tensor in its two tangent arguments. -/
theorem rescaleConnectionTensor_comm (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (f : M → ℝ) (x : M) (v w : TangentSpace I x) :
    g.rescaleConnectionTensor f x v w = g.rescaleConnectionTensor f x w v := by
  simp only [rescaleConnectionTensor_def, smul_apply, g.conformalTwistForm_comm]

/-- Pairing the conformal connection tensor against a third tangent vector `z`. -/
theorem apply_rescaleConnectionTensor (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (f : M → ℝ) (x : M) (v w z : TangentSpace I x) :
    g x (g.rescaleConnectionTensor f x v w) z =
      (2 * f x)⁻¹ * (mvfderiv I f x w * g x v z + mvfderiv I f x v * g x w z -
        mvfderiv I f x z * g x v w) := by
  simp only [rescaleConnectionTensor_def, smul_apply, map_smul, smul_eq_mul,
    g.apply_conformalTwistForm]

/-- For an exponential conformal factor `f = fun y ↦ Real.exp (2 * φ y)`, the conformal
connection tensor equals `g.conformalTwistForm (mvfderiv I φ)`. -/
theorem rescaleConnectionTensor_exp_two_mul
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {φ : M → ℝ} {x : M} (hφ : MDiffAt φ x) :
    g.rescaleConnectionTensor (fun y ↦ Real.exp (2 * φ y)) x =
      g.conformalTwistForm (mvfderiv I φ) x := by
  ext v w
  have hd : mvfderiv I (fun y ↦ Real.exp (2 * φ y)) x =
      (2 * Real.exp (2 * φ x)) • mvfderiv I φ x := by
    ext u; simp only [mvfderiv_exp_const_mul hφ 2 u, smul_apply, smul_eq_mul]
  have hsharp : g.sharp x (((2 * Real.exp (2 * φ x)) • mvfderiv I φ x :
        TangentSpace I x →L[ℝ] ℝ)) =
      (2 * Real.exp (2 * φ x)) • g.sharp x (mvfderiv I φ x) :=
    map_smul (g.sharp x) (2 * Real.exp (2 * φ x)) (mvfderiv I φ x).toLinearMap
  rw [rescaleConnectionTensor_apply, conformalTwistForm_apply, hd, hsharp]
  simp only [smul_apply, smul_sub, smul_add, smul_smul, smul_eq_mul]
  field_simp [(Real.exp_pos _).ne']

/-- For a nowhere-vanishing smooth function `f` and smooth vector fields `Y, Z`, the field
`y ↦ g.rescaleConnectionTensor f y (Y y) (Z y)` is smooth. -/
theorem contMDiff_rescaleConnectionTensor_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf₀ : ∀ x, f x ≠ 0)
    {Y Z : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) :
    CMDiff ∞ (T% (fun y ↦ g.rescaleConnectionTensor f y (Y y) (Z y))) := by
  have hdf : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) y (mvfderiv I f y)) :=
    hf.contMDiff_totalSpaceMk_mvfderiv (n := ∞)
  have htw := g.contMDiff_conformalTransitionTensor_apply_of_le le_rfl hdf hY hZ
  have hsc : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ (2 * f y)⁻¹) :=
    (contMDiff_const.mul hf).inv₀ fun y ↦ mul_ne_zero two_ne_zero (hf₀ y)
  exact (hsc.smul_section htw).congr fun _ ↦ rfl

/-- **Levi-Civita connection under conformal rescaling**: if `cov` is a Levi-Civita connection of
`g`, then `cov.addOneForm (g.rescaleConnectionTensor f)` is a Levi-Civita connection of
`g.rescale f hf hf₀`. -/
theorem IsLeviCivitaConnection.rescale
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hcov : g.IsLeviCivitaConnection cov)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf₀ : ∀ x, f x ≠ 0) :
    (g.rescale f hf hf₀).IsLeviCivitaConnection
      (cov.addOneForm (g.rescaleConnectionTensor f)) := by
  have ht : (cov.addOneForm (g.rescaleConnectionTensor f)).torsion = 0 := by
    rw [← isTorsionFree_iff_torsion_eq_zero]
    exact isTorsionFree_addOneForm
      ((isTorsionFree_iff_torsion_eq_zero cov).2 hcov.torsion)
      (g.rescaleConnectionTensor_comm f)
  refine ⟨isMetricCompatible_iff.mpr fun x X Y Z hX hY hZ ↦ ?_, ht⟩
  have hfx : MDiffAt f x := hf.mdifferentiableAt (by simp)
  have hgYZ : MDiffAt (fun y ↦ g y (Y y) (Z y)) x := g.mdifferentiableAt_apply (by simp) hY hZ
  have hA1 := g.apply_rescaleConnectionTensor f x (Y x) (X x) (Z x)
  have hA2 : g x (Y x) (g.rescaleConnectionTensor f x (Z x) (X x)) =
      (2 * f x)⁻¹ * (mvfderiv I f x (X x) * g x (Z x) (Y x) +
        mvfderiv I f x (Z x) * g x (X x) (Y x) -
        mvfderiv I f x (Y x) * g x (Z x) (X x)) := by
    rw [g.apply_comm x (Y x), g.apply_rescaleConnectionTensor]
  change mvfderiv I (fun y ↦ f y * g y (Y y) (Z y)) x (X x) = _
  rw [mvfderiv_fun_mul hfx hgYZ]
  simp only [add_apply, smul_apply, smul_eq_mul, rescale_apply, addOneForm_apply, map_add,
    hA1, hA2, hcov.isMetricCompatible.mvfderiv_eq hY hZ (X x)]
  rw [g.apply_comm x (Z x) (Y x), g.apply_comm x (X x) (Y x), g.apply_comm x (Z x) (X x)]
  field_simp [hf₀ x]
  ring

/-- **Levi-Civita connection under exponential conformal rescaling**: for `f = exp (2 φ)`,
`cov.addOneForm (g.conformalTwistForm (mvfderiv I φ))` is a Levi-Civita connection of
`g.rescale (fun y ↦ Real.exp (2 * φ y)) ...`. -/
theorem IsLeviCivitaConnection.rescale_exp
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hcov : g.IsLeviCivitaConnection cov)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) :
    (g.rescale (fun y ↦ Real.exp (2 * φ y))
        (Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hφ))
        (fun _ ↦ (Real.exp_pos _).ne')).IsLeviCivitaConnection
      (cov.addOneForm (g.conformalTwistForm (mvfderiv I φ))) := by
  have heq : g.rescaleConnectionTensor (fun y ↦ Real.exp (2 * φ y)) =
      g.conformalTwistForm (mvfderiv I φ) :=
    funext fun y ↦ g.rescaleConnectionTensor_exp_two_mul (hφ.mdifferentiableAt (by simp))
  rw [← heq]
  exact hcov.rescale _ _

/-- The canonical Levi-Civita connection of `g.rescale f hf hf₀` acts on differentiable vector
fields as `g.leviCivitaConnection` plus `g.rescaleConnectionTensor f`. -/
theorem leviCivitaConnection_rescale_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf₀ : ∀ x, f x ≠ 0)
    {Y : Π x : M, TangentSpace I x} {x : M} (hY : MDiffAt (T% Y) x) (v : TangentSpace I x) :
    (g.rescale f hf hf₀).leviCivitaConnection Y x v =
      g.leviCivitaConnection Y x v + g.rescaleConnectionTensor f x (Y x) v := by
  have hlc := g.isLeviCivitaConnection_leviCivitaConnection.rescale hf hf₀
  exact ((g.rescale f hf hf₀).isLeviCivitaConnection_leviCivitaConnection.uniqueness
    hlc hY v).trans rfl

/-- The canonical Levi-Civita connection of `exp (2 φ) g` acts on differentiable vector fields as
`g.leviCivitaConnection` plus `g.conformalTwistForm (mvfderiv I φ)`. -/
theorem leviCivitaConnection_rescale_exp_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    {Y : Π x : M, TangentSpace I x} {x : M} (hY : MDiffAt (T% Y) x) (v : TangentSpace I x) :
    (g.rescale (fun y ↦ Real.exp (2 * φ y))
        (Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hφ))
        (fun _ ↦ (Real.exp_pos _).ne')).leviCivitaConnection Y x v =
      g.leviCivitaConnection Y x v + g.conformalTwistForm (mvfderiv I φ) x (Y x) v := by
  have hlc := g.isLeviCivitaConnection_leviCivitaConnection.rescale_exp hφ
  exact (isLeviCivitaConnection_leviCivitaConnection _ |>.uniqueness hlc hY v).trans rfl

end ConformalConnection

end TauCeti.Manifold.ContMDiffNondegenerateMetric

/-! ### 2. Conformal Twists: Regularity, 1-Forms, and Skew-Ricci Curvature -/

namespace PseudoRiemannian

open TauCeti.Manifold

section AddOneFormRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Adding a constant multiple `c • g.conformalTwistForm α` of a smooth conformal twist form to a
smooth covariant derivative produces a smooth covariant derivative. -/
theorem contMDiffCovariantDerivative_addOneForm_conformalTwistForm [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [hcov : ContMDiffCovariantDerivative cov ∞]
    {α : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hα : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) y (α y)))
    (c : ℝ) :
    ContMDiffCovariantDerivative (cov.addOneForm (c • g.conformalTwistForm α)) ∞ :=
  hcov.addOneForm ((contMDiff_const (c := c)).smul_section (g.contMDiff_conformalTwistForm hα))

end AddOneFormRegularity

section OneFormConformalTwist

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Leibniz rule for the induced covariant derivative of a scalar-rescaled 1-form `φ • β`:
`(∇_u (φ β))(v) = dφ_x(u) β_x(v) + φ(x) (∇_u β)(v)`. -/
theorem hom_trivial_smul_apply
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {φ : M → ℝ} {β : (x : M) → TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hφ : MDiffAt φ x)
    (hβ : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z ↦ TangentSpace I z →L[ℝ] Bundle.Trivial M ℝ z) y (β y)) x)
    (u v : TangentSpace I x) :
    cov.hom (CovariantDerivative.trivial ℝ) (fun y ↦ φ y • β y) x u v =
      mvfderiv I φ x u * β x v + φ x * cov.hom (CovariantDerivative.trivial ℝ) β x u v := by
  have hleib := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦ L u v)
    ((cov.hom (CovariantDerivative.trivial ℝ)).isCovariantDerivativeOnUniv.leibniz hβ hφ)
  have hsmul : (fun y ↦ φ y • β y) = φ • β := rfl
  rw [hsmul, hleib]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

/-- Induced covariant derivative of a differentiable 1-form `β` under a connection shifted by an
endomorphism-valued 1-form `A`: `((∇ + A)_u β)(v) = (∇_u β)(v) - β(A(v, u))`. -/
theorem hom_addOneForm_trivial_apply
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (A : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    {β : (x : M) → TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hβ : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z ↦ TangentSpace I z →L[ℝ] Bundle.Trivial M ℝ z) y (β y)) x)
    (u v : TangentSpace I x) :
    (cov.addOneForm A).hom (CovariantDerivative.trivial ℝ) β x u v =
      cov.hom (CovariantDerivative.trivial ℝ) β x u v - β x (A x v u) := by
  let V : Π y : M, TangentSpace I y := FiberBundle.extend E v
  have hV : MDiffAt (T% V) x := FiberBundle.mdifferentiableAt_extend I E v
  have hVx : V x = v := FiberBundle.extend_apply_self E v
  rw [← hVx, (cov.addOneForm A).hom_apply (CovariantDerivative.trivial ℝ) hβ hV u,
    cov.hom_apply (CovariantDerivative.trivial ℝ) hβ hV u,
    CovariantDerivative.addOneForm_apply, add_apply, map_add, hVx]
  ring

/-- Induced covariant derivative of a differentiable 1-form `β` under a conformal twist
`cov' = cov.addOneForm (c • g.conformalTwistForm α)`:
`(∇'_u β)(v) = (∇_u β)(v) - c (α(u) β(v) + α(v) β(u) - g(α♯, β♯) g(u, v))`. -/
theorem hom_addOneForm_conformalTwistForm_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (α : (x : M) → TangentSpace I x →L[ℝ] ℝ) (c : ℝ)
    {β : (x : M) → TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hβ : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z ↦ TangentSpace I z →L[ℝ] Bundle.Trivial M ℝ z) y (β y)) x)
    (u v : TangentSpace I x) :
    (cov.addOneForm (c • g.conformalTwistForm α)).hom (CovariantDerivative.trivial ℝ) β x u v =
      cov.hom (CovariantDerivative.trivial ℝ) β x u v -
        c * (α x u * β x v + α x v * β x u -
          g x (g.sharp x (α x)) (g.sharp x (β x)) * g x u v) := by
  rw [hom_addOneForm_trivial_apply cov (c • g.conformalTwistForm α) hβ u v]
  have hbsharp : β x (g.sharp x (α x)) = g x (g.sharp x (α x)) (g.sharp x (β x)) := by
    rw [g.apply_comm x (g.sharp x (α x)) (g.sharp x (β x))]
    exact (g.apply_sharp_apply x (β x) (g.sharp x (α x))).symm
  have hca : (c • g.conformalTwistForm α) x = c • g.conformalTwistForm α x := rfl
  rw [hca]
  simp only [smul_apply, ContMDiffNondegenerateMetric.conformalTwistForm_apply,
    map_smul, map_sub, map_add, smul_eq_mul, hbsharp, g.apply_comm x v u]
  ring

end OneFormConformalTwist

section SkewRicci

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Trace of the conformal twist tensor**: `tr (w ↦ g.conformalTwistForm α x z w) =
(dim M) * α x z`. -/
theorem trace_conformalTwistForm
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (α : (x : M) → TangentSpace I x →L[ℝ] ℝ) (x : M) (z : TangentSpace I x) :
    LinearMap.trace ℝ (TangentSpace I x) (g.conformalTwistForm α x z).toLinearMap =
      (Module.finrank ℝ E : ℝ) * α x z := by
  have hlin : (g.conformalTwistForm α x z).toLinearMap =
      (α x).toLinearMap.smulRight z + α x z • LinearMap.id -
        (g x z).toLinearMap.smulRight (g.sharp x (α x)) := by
    ext w
    simp [ContMDiffNondegenerateMetric.conformalTwistForm_apply]
  rw [hlin, map_sub, map_add, map_smul, LinearMap.trace_id, LinearMap.trace_smulRight,
    LinearMap.trace_smulRight]
  have hsharp : (g x z).toLinearMap (g.sharp x (α x)) = α x z := g.apply_apply_sharp x (α x) z
  have hdim : (Module.finrank ℝ (TangentSpace I x) : ℝ) = (Module.finrank ℝ E : ℝ) := by
    rw [(tangentSpaceCastModel I x).toLinearEquiv.finrank_eq]
  rw [hsharp, hdim]
  simp only [ContinuousLinearMap.coe_coe, smul_eq_mul]
  ring

variable [T2Space M]

private theorem curvature_flip_addOneForm_conformalTwistForm
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] (ht : cov.torsion = 0)
    {α : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hα : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) y (α y)))
    (c : ℝ)
    [ContMDiffCovariantDerivative (cov.addOneForm (c • g.conformalTwistForm α)) ∞]
    (x : M) {X Y : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) :
    let A := c • g.conformalTwistForm α
    let cov' := cov.addOneForm A
    (((cov'.curvatureTensor x).flip (X x)).flip (Y x)) =
      (((cov.curvatureTensor x).flip (X x)).flip (Y x)) +
        (cov (fun y ↦ A y (Y y) (X y)) x -
          (A x (X x)).comp (cov Y x) -
          (A x (Y x)).comp (cov X x)).toLinearMap -
        (cov.hom cov (fun y ↦ A y (Y y)) x (X x) - A x (cov Y x (X x))).toLinearMap +
        (A x (A x (Y x) (X x))).toLinearMap -
        (A x (X x)).toLinearMap.comp (A x (Y x)).toLinearMap := by
  intro A cov'
  have hA : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E)
        (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] TangentSpace I z)
        y (A y)) :=
    (contMDiff_const (c := c)).smul_section (g.contMDiff_conformalTwistForm hα)
  have hAY : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (A y (Y y))) :=
    hA.clm_bundle_apply hY
  ext w
  obtain ⟨W, hW, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  have hcurv' : (((cov'.curvatureTensor x).flip (X x)).flip (Y x)) (W x) =
      cov'.curvatureOperator W X Y x := by
    simp only [LinearMap.flip_apply]; exact cov'.curvatureTensor_apply x hW hX hY
  have hcurv : (((cov.curvatureTensor x).flip (X x)).flip (Y x)) (W x) =
      cov.curvatureOperator W X Y x := by
    simp only [LinearMap.flip_apply]; exact cov.curvatureTensor_apply x hW hX hY
  have hWY := (cov.contMDiff_apply hW hY).mdifferentiableAt (x := x) (by simp)
  have hXY := (cov.contMDiff_apply hX hY).mdifferentiableAt (x := x) (by simp)
  have hAWY : MDiffAt (T% (fun y ↦ A y (Y y) (W y))) x :=
    (hAY.clm_bundle_apply hW).mdifferentiableAt (by simp)
  have hAXY : MDiffAt (T% (fun y ↦ A y (Y y) (X y))) x :=
    (hAY.clm_bundle_apply hX).mdifferentiableAt (by simp)
  have hadd := CovariantDerivative.curvatureOperator_addOneForm_of_torsion_eq_zero cov ht A
    (hW.mdifferentiableAt (by simp)) (hX.mdifferentiableAt (by simp)) hWY hXY hAWY hAXY
  have hhom : cov.hom cov (fun y ↦ A y (Y y)) x (X x) (W x) =
      cov (fun y ↦ A y (Y y) (W y)) x (X x) - A x (Y x) (cov W x (X x)) :=
    cov.hom_apply cov (hAY.mdifferentiableAt (by simp)) (hW.mdifferentiableAt (by simp)) (X x)
  have hAcomm (a b : TangentSpace I x) : A x a b = A x b a := by
    simp only [A, Pi.smul_apply, smul_apply, g.conformalTwistForm_comm]
  rw [hcurv', hadd, ← hcurv]
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe, sub_apply, ContinuousLinearMap.comp_apply,
    hhom, hAcomm (cov Y x (W x)) (X x), hAcomm (A x (Y x) (W x)) (X x)]
  abel

/-- **Skew-symmetric part of the Ricci tensor under a conformal twist** for any smooth
torsion-free connection `cov`:
`(cov'.ricciTensor x u v - cov'.ricciTensor x v u) =
  (cov.ricciTensor x u v - cov.ricciTensor x v u) - (c * finrank ℝ E) * dα_x(u, v)`. -/
theorem ricciTensor_addOneForm_conformalTwistForm_sub
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] (ht : cov.torsion = 0)
    {α : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hα : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) y (α y)))
    (c : ℝ)
    [ContMDiffCovariantDerivative (cov.addOneForm (c • g.conformalTwistForm α)) ∞]
    (x : M) (u v : TangentSpace I x) :
    let cov' := cov.addOneForm (c • g.conformalTwistForm α)
    cov'.ricciTensor x u v - cov'.ricciTensor x v u =
      (cov.ricciTensor x u v - cov.ricciTensor x v u) -
        (c * (Module.finrank ℝ E : ℝ)) *
          TauCeti.mextDeriv (fun y ↦
            ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) ℝ 0 (α y))
            x ![u, v] := by
  intro cov'
  let A := c • g.conformalTwistForm α
  have hA : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E)
        (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] TangentSpace I z)
        y (A y)) :=
    (contMDiff_const (c := c)).smul_section (g.contMDiff_conformalTwistForm hα)
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have hAcomm (y : M) (a b : TangentSpace I y) : A y a b = A y b a := by
    simp only [A, Pi.smul_apply, smul_apply, g.conformalTwistForm_comm]
  have htrace_A (y : M) (z : TangentSpace I y) :
      LinearMap.trace ℝ (TangentSpace I y) (A y z).toLinearMap =
        c * (Module.finrank ℝ E : ℝ) * α y z := by
    have heq : (A y z).toLinearMap = c • (g.conformalTwistForm α y z).toLinearMap := by
      ext w; rfl
    rw [heq, map_smul, smul_eq_mul, trace_conformalTwistForm, mul_assoc]
  have hmid (P Q : Π y : M, TangentSpace I y) (hP : CMDiff ∞ (T% P)) (hQ : CMDiff ∞ (T% Q)) :
      LinearMap.trace ℝ (TangentSpace I x)
        (cov.hom cov (fun y ↦ A y (Q y)) x (P x) - A x (cov Q x (P x))).toLinearMap =
      (c * (Module.finrank ℝ E : ℝ)) *
        cov.hom (CovariantDerivative.trivial ℝ) α x (P x) (Q x) := by
    have hAQ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (A y (Q y))) :=
      hA.clm_bundle_apply hQ
    have htr_fun : (fun y ↦ LinearMap.trace ℝ (TangentSpace I y) (A y (Q y)).toLinearMap) =
        (c * (Module.finrank ℝ E : ℝ)) • fun y ↦ α y (Q y) :=
      funext fun y ↦ htrace_A y (Q y)
    rw [ContinuousLinearMap.toLinearMap_sub, map_sub,
      ← CovariantDerivative.mvfderiv_trace_eq_trace_hom cov
        (hAQ.mdifferentiableAt (by simp)) (P x),
      htr_fun, TauCeti.mvfderiv_const_smul_field, htrace_A]
    simp only [smul_apply, smul_eq_mul]
    rw [cov.hom_apply (CovariantDerivative.trivial ℝ) (hα.mdifferentiableAt (by simp))
      (hQ.mdifferentiableAt (by simp)) (P x), CovariantDerivative.trivial_apply]
    ring
  have hS2 :
      (cov (fun y ↦ A y (Y y) (X y)) x - (A x (X x)).comp (cov Y x) -
        (A x (Y x)).comp (cov X x)).toLinearMap =
      (cov (fun y ↦ A y (X y) (Y y)) x - (A x (Y x)).comp (cov X x) -
        (A x (X x)).comp (cov Y x)).toLinearMap := by
    ext w
    have hfun : (fun y ↦ A y (Y y) (X y)) = fun y ↦ A y (X y) (Y y) :=
      funext fun y ↦ hAcomm y (Y y) (X y)
    simp only [ContinuousLinearMap.coe_coe, sub_apply, hfun]
    abel
  have hcomp_trace :
      LinearMap.trace ℝ (TangentSpace I x)
        ((A x (X x)).toLinearMap.comp (A x (Y x)).toLinearMap) =
      LinearMap.trace ℝ (TangentSpace I x)
        ((A x (Y x)).toLinearMap.comp (A x (X x)).toLinearMap) :=
    LinearMap.trace_comp_comm' _ _
  have hRuv := congrArg (LinearMap.trace ℝ (TangentSpace I x))
    (curvature_flip_addOneForm_conformalTwistForm g cov ht hα c x hX hY)
  have hRvu := congrArg (LinearMap.trace ℝ (TangentSpace I x))
    (curvature_flip_addOneForm_conformalTwistForm g cov ht hα c x hY hX)
  rw [← cov'.ricciTensor_apply] at hRuv hRvu
  simp only [map_sub, map_add, ← cov.ricciTensor_apply] at hRuv hRvu
  rw [hmid X Y hX hY] at hRuv
  rw [hmid Y X hY hX] at hRvu
  have hA_symm_val : A x (Y x) (X x) = A x (X x) (Y x) := hAcomm x (Y x) (X x)
  have hext := cov.mextDeriv_ofSubsingleton_of_torsion_eq_zero (congrFun ht x)
    (hα.mdifferentiableAt (by simp)) (X x) (Y x)
  rw [hRuv, hRvu, hS2, hA_symm_val, hcomp_trace, hext]
  ring

/-- **Skew-symmetric part of the Ricci tensor for a twisted Levi-Civita connection**: when `cov`
is a Levi-Civita connection of `g`, its own Ricci tensor is symmetric, so
`cov'.ricciTensor x u v - cov'.ricciTensor x v u = -(c * dim M) * dα_x(u, v)`. -/
theorem isLeviCivitaConnection_ricciTensor_addOneForm_conformalTwistForm_sub
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov)
    {α : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hα : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) y (α y)))
    (c : ℝ) [ContMDiffCovariantDerivative (cov.addOneForm (c • g.conformalTwistForm α)) ∞]
    (x : M) (u v : TangentSpace I x) :
    let cov' := cov.addOneForm (c • g.conformalTwistForm α)
    cov'.ricciTensor x u v - cov'.ricciTensor x v u = -(c * (Module.finrank ℝ E : ℝ)) *
      TauCeti.mextDeriv (fun y ↦
        ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) ℝ 0 (α y)) x ![u, v] := by
  have h := ricciTensor_addOneForm_conformalTwistForm_sub g cov hcov.torsion hα c x u v
  rw [hcov.ricciTensor_comm x u v, sub_self, zero_sub] at h
  simpa [neg_mul] using h

/-- Specialization of the skew-Ricci identity to `c = -m`:
`cov'.ricciTensor x u v - cov'.ricciTensor x v u = (m * dim M) * dα_x(u, v)`. -/
theorem isLeviCivitaConnection_ricciTensor_addOneForm_conformalTwistForm_sub_neg
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov)
    {α : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hα : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) y (α y)))
    (m : ℝ) [ContMDiffCovariantDerivative (cov.addOneForm ((-m) • g.conformalTwistForm α)) ∞]
    (x : M) (u v : TangentSpace I x) :
    let cov' := cov.addOneForm ((-m) • g.conformalTwistForm α)
    cov'.ricciTensor x u v - cov'.ricciTensor x v u = (m * (Module.finrank ℝ E : ℝ)) *
      TauCeti.mextDeriv (fun y ↦
        ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) ℝ 0 (α y)) x ![u, v] := by
  simpa [neg_mul, neg_neg] using
    isLeviCivitaConnection_ricciTensor_addOneForm_conformalTwistForm_sub g hcov hα (-m) x u v

/-- Transpose skew-symmetrized Ricci form under `c = -m`:
`2⁻¹ * (cov'.ricciTensor x v u - cov'.ricciTensor x u v) = -(m * dim M / 2) * dα_x(u, v)`. -/
theorem isLeviCivitaConnection_ricciTensor_addOneForm_conformalTwistForm_half_sub
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov)
    {α : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hα : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) y (α y)))
    (m : ℝ) [ContMDiffCovariantDerivative (cov.addOneForm ((-m) • g.conformalTwistForm α)) ∞]
    (x : M) (u v : TangentSpace I x) :
    let cov' := cov.addOneForm ((-m) • g.conformalTwistForm α)
    2⁻¹ * (cov'.ricciTensor x v u - cov'.ricciTensor x u v) = -(m * (Module.finrank ℝ E : ℝ) / 2) *
      TauCeti.mextDeriv (fun y ↦
        ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) ℝ 0 (α y)) x ![u, v] := by
  have h := isLeviCivitaConnection_ricciTensor_addOneForm_conformalTwistForm_sub_neg
    g hcov hα m x u v
  linarith

end SkewRicci

/-! ### 3. Minkowski 3-Space Witnesses -/

section MinkowskiWitnesses

/-- The flat connection (ordinary Fréchet differentiation) is compatible with `minkowskiMetric3`. -/
theorem isMetricCompatible_minkowskiMetric3_flat :
    minkowskiMetric3.IsMetricCompatible
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3))) := by
  let cov0 := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3))
  rw [ContMDiffNondegenerateMetric.isMetricCompatible_def]
  intro x Y Z hY hZ v
  have hfY := TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hY
  have hfZ := TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hZ
  have hd := (minkowskiBilin3CLM.isBoundedBilinearMap.hasFDerivAt (p := (Y x, Z x))).comp x
    (hfY.hasFDerivAt.prodMk hfZ.hasFDerivAt)
  have hY' := leviCivitaConnection_eq_fderiv_model_space (x := x) hfY v
  have hZ' := leviCivitaConnection_eq_fderiv_model_space (x := x) hfZ v
  have hfun : (fun y ↦ minkowskiMetric3 y (Y y) (Z y)) =
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        minkowskiBilin3CLM p.1 p.2) ∘ fun y ↦ (Y y, Z y) :=
    funext fun y ↦ minkowskiMetric3_apply y (Y y) (Z y)
  rw [TauCeti.mvfderiv_eq_fderiv_apply, hfun, hd.fderiv]
  simp only [minkowskiMetric3_apply]
  change minkowskiBilin3CLM (Y x) (fderiv ℝ Z x v) +
      minkowskiBilin3CLM (fderiv ℝ Y x v) (Z x) =
    minkowskiBilin3CLM (cov0 Y x v) (Z x) + minkowskiBilin3CLM (Y x) (cov0 Z x v)
  change cov0 Y x v = fderiv ℝ Y x v at hY'
  change cov0 Z x v = fderiv ℝ Z x v at hZ'
  rw [hY', hZ', add_comm]

/-- The flat connection is a Levi-Civita connection of `minkowskiMetric3`. -/
theorem isLeviCivitaConnection_minkowskiMetric3_flat :
    minkowskiMetric3.IsLeviCivitaConnection
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3))) :=
  ⟨isMetricCompatible_minkowskiMetric3_flat,
    CovariantDerivative.torsion_leviCivitaConnection_eq_zero _⟩

/-- Non-trivial skew-Ricci witness on Minkowski 3-space: for `α₁ = x₀ dx₁` (`dα₁(e₀, e₁) = 1`),
`cov' = cov0 + c C_g(α₁)` has `Ric^{cov'}_0(e₀, e₁) - Ric^{cov'}_0(e₁, e₀) = -3 c` (nonzero for
`c ≠ 0`), whereas the closed 1-form `α₂ = dx₀ + dx₂` yields zero skew-Ricci part. -/
theorem minkowskiMetric3_ricciTensor_skew_witness (c : ℝ) :
    let cov0 := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3))
    let p₁ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 1
    let p₀₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0 + EuclideanSpace.proj 2
    let α₁ : (x : EuclideanSpace ℝ (Fin 3)) →
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x →L[ℝ] ℝ :=
      fun x ↦ (x 0) • mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p₁ x
    let α₂ : (x : EuclideanSpace ℝ (Fin 3)) →
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x →L[ℝ] ℝ :=
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p₀₂
    let cov1 := cov0.addOneForm (c • minkowskiMetric3.conformalTwistForm α₁)
    let cov2 := cov0.addOneForm (c • minkowskiMetric3.conformalTwistForm α₂)
    let e₀ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (0 : EuclideanSpace ℝ (Fin 3)) :=
      EuclideanSpace.basisFun (Fin 3) ℝ 0
    let e₁ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (0 : EuclideanSpace ℝ (Fin 3)) :=
      EuclideanSpace.basisFun (Fin 3) ℝ 1
    ∃ (_ : ContMDiffCovariantDerivative cov1 ∞) (_ : ContMDiffCovariantDerivative cov2 ∞),
      (cov1.ricciTensor 0 e₀ e₁ - cov1.ricciTensor 0 e₁ e₀ = -3 * c) ∧
      (cov2.ricciTensor 0 e₀ e₁ - cov2.ricciTensor 0 e₁ e₀ = 0) := by
  intro cov0 p₁ p₀₂ α₁ α₂ cov1 cov2 e₀ e₁
  let p₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hp₁ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) ∞
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
        (E := fun z ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) z →L[ℝ] ℝ) y
        (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p₁ y)) :=
    p₁.contDiff.contMDiff.contMDiff_totalSpaceMk_mvfderiv (n := ∞)
  have hα₁ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) ∞
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
        (E := fun z ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) z →L[ℝ] ℝ) y (α₁ y)) :=
    p₀.contDiff.contMDiff.smul_section hp₁
  have hα₂ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) ∞
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
        (E := fun z ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) z →L[ℝ] ℝ) y (α₂ y)) :=
    p₀₂.contDiff.contMDiff.contMDiff_totalSpaceMk_mvfderiv (n := ∞)
  let inst1 : ContMDiffCovariantDerivative cov1 ∞ :=
    contMDiffCovariantDerivative_addOneForm_conformalTwistForm minkowskiMetric3 cov0 hα₁ c
  let inst2 : ContMDiffCovariantDerivative cov2 ∞ :=
    contMDiffCovariantDerivative_addOneForm_conformalTwistForm minkowskiMetric3 cov0 hα₂ c
  let b₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.basisFun (Fin 3) ℝ 0
  let b₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.basisFun (Fin 3) ℝ 1
  let V₀ : Π y : EuclideanSpace ℝ (Fin 3), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y :=
    fun _ ↦ b₀
  let V₁ : Π y : EuclideanSpace ℝ (Fin 3), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y :=
    fun _ ↦ b₁
  have hV₀ : MDiffAt (T% V₀) 0 :=
    ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const).mdifferentiableAt (by simp)
  have hV₁ : MDiffAt (T% V₁) 0 :=
    ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const).mdifferentiableAt (by simp)
  have hpar0 : cov0 V₀ 0 = 0 := leviCivitaConnection_const_model_space b₀ 0
  have hpar1 : cov0 V₁ 0 = 0 := leviCivitaConnection_const_model_space b₁ 0
  have ht0 : cov0.torsion 0 = 0 := congrFun isLeviCivitaConnection_minkowskiMetric3_flat.torsion 0
  have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) = 3 := by
    norm_num [finrank_euclideanSpace]
  have hd_eval (α : (x : EuclideanSpace ℝ (Fin 3)) →
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x →L[ℝ] ℝ)
      (hα : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) ∞
        (fun y : EuclideanSpace ℝ (Fin 3) ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
          (E := fun z ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) z →L[ℝ] ℝ) y (α y))) :
      TauCeti.mextDeriv (fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y) ℝ 0 (α y)) 0 ![e₀, e₁] =
        mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun y ↦ α y (V₁ y)) 0 e₀ -
        mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun y ↦ α y (V₀ y)) 0 e₁ := by
    have hext := cov0.mextDeriv_ofSubsingleton_of_torsion_eq_zero ht0
      (hα.mdifferentiableAt (by simp)) e₀ e₁
    have hh01 := cov0.hom_apply (CovariantDerivative.trivial ℝ)
      (hα.mdifferentiableAt (by simp)) hV₁ e₀
    have hh10 := cov0.hom_apply (CovariantDerivative.trivial ℝ)
      (hα.mdifferentiableAt (by simp)) hV₀ e₁
    simp only [hpar0, hpar1, zero_apply, map_zero, sub_zero,
      CovariantDerivative.trivial_apply] at hh01 hh10
    exact hext.trans (congrArg₂ Sub.sub hh01 hh10)
  refine ⟨inst1, inst2, ?_, ?_⟩
  · have hskew := isLeviCivitaConnection_ricciTensor_addOneForm_conformalTwistForm_sub
      minkowskiMetric3 isLeviCivitaConnection_minkowskiMetric3_flat hα₁ c 0 e₀ e₁
    have hf01 : (fun y : EuclideanSpace ℝ (Fin 3) ↦ α₁ y (V₁ y)) = p₀ := by
      funext y; change (y 0) * mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p₁ y (V₁ y) = p₀ y
      rw [TauCeti.mvfderiv_eq_fderiv_apply, p₁.fderiv]; simp [V₁, p₀, p₁, b₁]
    have hf10 : (fun y : EuclideanSpace ℝ (Fin 3) ↦ α₁ y (V₀ y)) = 0 := by
      funext y; change (y 0) * mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p₁ y (V₀ y) = 0
      rw [TauCeti.mvfderiv_eq_fderiv_apply, p₁.fderiv]; simp [V₀, p₁, b₀]
    rw [hd_eval α₁ hα₁, hf01, hf10, TauCeti.mvfderiv_eq_fderiv_apply, p₀.fderiv,
      mvfderiv_zero, zero_apply, sub_zero, hdim] at hskew
    have hp0 : p₀ e₀ = 1 := by change p₀ b₀ = 1; simp [p₀, b₀]
    rw [hp0, mul_one] at hskew; linarith
  · have hskew := isLeviCivitaConnection_ricciTensor_addOneForm_conformalTwistForm_sub
      minkowskiMetric3 isLeviCivitaConnection_minkowskiMetric3_flat hα₂ c 0 e₀ e₁
    have hf01 : (fun y : EuclideanSpace ℝ (Fin 3) ↦ α₂ y (V₁ y)) = 0 := by
      funext y; change mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p₀₂ y (V₁ y) = 0
      rw [TauCeti.mvfderiv_eq_fderiv_apply, p₀₂.fderiv]; simp [V₁, p₀₂, b₁]
    have hf10 : (fun y : EuclideanSpace ℝ (Fin 3) ↦ α₂ y (V₀ y)) = fun _ ↦ 1 := by
      funext y; change mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p₀₂ y (V₀ y) = 1
      rw [TauCeti.mvfderiv_eq_fderiv_apply, p₀₂.fderiv]; simp [V₀, p₀₂, b₀]
    rw [hd_eval α₂ hα₂, hf01, hf10, mvfderiv_zero, mvfderiv_const] at hskew
    simp only [zero_apply, sub_self, mul_zero] at hskew
    exact hskew

end MinkowskiWitnesses

end PseudoRiemannian
