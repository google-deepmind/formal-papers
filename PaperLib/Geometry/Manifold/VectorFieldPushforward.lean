/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.Geometry.Manifold.Algebra.SMul
public import TauCeti.Geometry.Manifold.Diffeomorph.Basic
public import TauCeti.Geometry.Manifold.Flow.Diffeomorph

import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Pushforward of Vector Fields Along Diffeomorphisms and Smooth Group Actions

For a diffeomorphism `φ : M ≃ₘ^n⟮I, I'⟯ N` between manifolds modeled on `(E, H)` and `(E', H')`
over a nontrivially normed field `𝕜`, this module develops the covariant pushforward `φ_* V` of
tangent vector fields, its lifting to bundled smooth sections of the tangent bundle, the resulting
linear group representation associated to a pointwise smooth group action, and the equivariance of
integral curves, proved unconditionally under standard Lean axioms:

1. **Pointwise vector-field pushforward**: `Diffeomorph.pushforwardVectorField` transports a raw
   tangent vector field `V : (x : M) → TangentSpace I x` to `(y : N) → TangentSpace I' y` via
   `VectorField.mpullback I' I φ.symm V`, satisfying `(φ_* V)(φ x) = dφ_x (V x)` and
   `d(φ⁻¹)_y ((φ_* V) y) = V (φ⁻¹ y)` whenever `n ≠ 0`, and preserving `C^m` regularity whenever
   `m + 1 ≤ n` without Banach completeness assumptions.
2. **Bundled smooth section pushforward**: for `C^∞` manifolds and `φ : M ≃ₘ⟮I, I'⟯ N`,
   `Diffeomorph.pushforwardSmoothVectorField` and
   `Diffeomorph.pushforwardSmoothVectorFieldLinearEquiv` upgrade `φ_*` to a `𝕜`-linear equivalence
   `Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ ≃ₗ[𝕜] Cₛ^∞⟮I'; E', (TangentSpace I' : N → Type _)⟯`
   functorial with respect to `Diffeomorph.refl`, `Diffeomorph.trans`, and `Diffeomorph.symm`.
3. **Linear group representation on smooth vector fields**: for `[ContMDiffConstSMul I ∞ G M]`,
   `Manifold.vectorFieldPushforwardRep` packages `g ↦ (Diffeomorph.constSmul I ∞ g)_*` into a
   covariant `Representation 𝕜 G` on bundled smooth vector fields.
4. **Integral curve equivariance and Euclidean realization**: `φ ∘ γ` is an integral curve of
   `φ_* V` (on a set, near a point, or globally) if and only if `γ` is an integral curve of `V`,
   specializing to smooth group orbits and `EuclideanSpace ℝ (Fin (d + 1))`.

## Main definitions

* `Diffeomorph.pushforwardVectorField`: pointwise covariant pushforward of a tangent vector field
  along a `C^n`-diffeomorphism `φ : M ≃ₘ^n⟮I, I'⟯ N`.
* `Diffeomorph.pushforwardSmoothVectorField`: pushforward of a bundled smooth (`C^∞`) section of
  the tangent bundle along a `C^∞`-diffeomorphism.
* `Diffeomorph.pushforwardSmoothVectorFieldLinearEquiv`: `𝕜`-linear equivalence on smooth tangent
  vector fields induced by pushforward along a `C^∞`-diffeomorphism.
* `Manifold.vectorFieldPushforwardRep`: linear group representation of a smooth group action on
  bundled smooth tangent vector fields.

## Main results

* `Diffeomorph.mfderiv_symm_pushforwardVectorField'`,
  `Diffeomorph.pushforwardVectorField_apply_apply'`,
  `Diffeomorph.pushforwardVectorField_eq_mfderivToContinuousLinearEquiv_symm`: pointwise
  derivative formulas characterizing `φ_* V` for `n ≠ 0`.
* `Diffeomorph.pushforwardVectorField_refl`, `Diffeomorph.pushforwardVectorField_trans'`,
  `PaperLib.Diffeomorph.pushforwardVectorField_symm_pushforwardVectorField'`,
  `PaperLib.Diffeomorph.pushforwardVectorField_pushforwardVectorField_symm'`,
  `Diffeomorph.pushforwardVectorField_zero`, `Diffeomorph.pushforwardVectorField_add`,
  `Diffeomorph.pushforwardVectorField_smul`, `Diffeomorph.pushforwardVectorField_fun_smul`:
  covariant functoriality and `𝕜`-linearity / `C(M, 𝕜)`-module law.
* `Diffeomorph.contMDiff_pushforwardVectorField`,
  `Diffeomorph.contMDiff_infty_pushforwardVectorField`: preservation of `C^m` regularity when
  `m + 1 ≤ n` and of `C^∞` smoothness.
* `Manifold.vectorFieldPushforwardRep_apply_smul`,
  `Manifold.mfderiv_inv_smul_vectorFieldPushforwardRep_apply`: evaluation and inversion laws for
  the pushforward group representation.
* `Diffeomorph.isMIntegralCurveOn_comp_iff'`, `Diffeomorph.isMIntegralCurve_comp_iff`,
  `Manifold.isMIntegralCurveOn_vectorFieldPushforwardRep_iff`,
  `Manifold.isMIntegralCurve_vectorFieldPushforwardRep_iff`: equivariance of integral curves under
  diffeomorphisms and smooth group actions.
* `Diffeomorph.pushforwardVectorField_toDiffeomorph`,
  `Manifold.euclidean_pushforwardVectorField_and_integralCurve`: model-space realization for
  continuous linear equivalences and `EuclideanSpace ℝ (Fin (d + 1))`.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218, 2013, Ch. 8--9,
  `doi:10.1007/978-1-4419-9982-5`.
* Frank W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Springer GTM 94,
  1983, `doi:10.1007/978-1-4757-1799-0`.
* Richard S. Palais, *A global formulation of the Lie theory of transformation groups*,
  Mem. Amer. Math. Soc. 22, 1957, `doi:10.1090/memo/0022`.
* Ivan Kolář, Peter W. Michor, and Jan Slovák, *Natural Operations in Differential Geometry*,
  Springer, 1993, `doi:10.1007/978-3-662-02950-3`.
* Jean Gallier and Jocelyn Quaintance, *Differential Geometry and Lie Groups: A Computational
  Perspective*, Springer, 2020, Ch. 7.
* Nikolaos Bousias, Stefanos Pertigkiozoglou, Kostas Daniilidis, George Pappas,
  *Symmetries-enhanced Multi-Agent Reinforcement Learning*, arXiv:2501.01136 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open Bundle Function Manifold
open scoped ContDiff Manifold Topology

namespace Diffeomorph

/-! ### 1. Pointwise Tangent Vector-Field Pushforward -/

section PointwisePushforward

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners 𝕜 E'' H''}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]
  {m n : ℕ∞ω}

/-- Pushforward `φ_* V` of a tangent vector field `V` on `M` along a diffeomorphism
`φ : M ≃ₘ^n⟮I, I'⟯ N`, defined via `VectorField.mpullback I' I φ.symm V` so that `(φ_* V) y` lies
directly in `TangentSpace I' y` without basepoint casts. -/
noncomputable def pushforwardVectorField (φ : M ≃ₘ^n⟮I, I'⟯ N)
    (V : (x : M) → TangentSpace I x) (y : N) : TangentSpace I' y :=
  VectorField.mpullback I' I φ.symm V y

/-- Unapplied characterization of `Diffeomorph.pushforwardVectorField` via `mpullback`. -/
theorem pushforwardVectorField_def (φ : M ≃ₘ^n⟮I, I'⟯ N) (V : (x : M) → TangentSpace I x) :
    φ.pushforwardVectorField V = VectorField.mpullback I' I φ.symm V := by rfl

/-- Pointwise formula for `Diffeomorph.pushforwardVectorField` via `(mfderiv I' I φ.symm y)⁻¹`. -/
theorem pushforwardVectorField_apply (φ : M ≃ₘ^n⟮I, I'⟯ N) (V : (x : M) → TangentSpace I x)
    (y : N) :
    φ.pushforwardVectorField V y = (mfderiv I' I φ.symm y).inverse (V (φ.symm y)) := by rfl

/-- Applying `mfderiv I' I φ.symm y` to `φ.pushforwardVectorField V y` recovers `V (φ.symm y)`
whenever `n ≠ 0`. -/
theorem mfderiv_symm_pushforwardVectorField' (φ : M ≃ₘ^n⟮I, I'⟯ N) (hn : n ≠ 0)
    (V : (x : M) → TangentSpace I x) (y : N) :
    mfderiv I' I φ.symm y (φ.pushforwardVectorField V y) = V (φ.symm y) :=
  φ.symm.mfderiv_apply_mpullback hn V y

@[simp]
theorem mfderiv_symm_pushforwardVectorField (φ : M ≃ₘ⟮I, I'⟯ N)
    (V : (x : M) → TangentSpace I x) (y : N) :
    mfderiv I' I φ.symm y (φ.pushforwardVectorField V y) = V (φ.symm y) :=
  φ.mfderiv_symm_pushforwardVectorField' (by simp) V y

/-- Equivalence with `(φ.symm.mfderivToContinuousLinearEquiv hn y).symm` when `n ≠ 0`. -/
theorem pushforwardVectorField_eq_mfderivToContinuousLinearEquiv_symm (φ : M ≃ₘ^n⟮I, I'⟯ N)
    (hn : n ≠ 0) (V : (x : M) → TangentSpace I x) (y : N) :
    φ.pushforwardVectorField V y =
      (φ.symm.mfderivToContinuousLinearEquiv hn y).symm (V (φ.symm y)) := by
  apply (φ.symm.mfderivToContinuousLinearEquiv hn y).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact (DFunLike.congr_fun (φ.symm.mfderivToContinuousLinearEquiv_coe hn)
    (φ.pushforwardVectorField V y)).trans (φ.mfderiv_symm_pushforwardVectorField' hn V y)

/-- Evaluating `φ.pushforwardVectorField V` at `φ x` yields `mfderiv I I' φ x (V x)` (`n ≠ 0`). -/
theorem pushforwardVectorField_apply_apply' (φ : M ≃ₘ^n⟮I, I'⟯ N) (hn : n ≠ 0)
    (V : (x : M) → TangentSpace I x) (x : M) :
    φ.pushforwardVectorField V (φ x) = mfderiv I I' φ x (V x) := by
  have h := congrArg (mfderiv I I' φ x) (φ.mfderiv_symm_pushforwardVectorField' hn V (φ x))
  rwa [φ.mfderiv_apply_mfderiv_symm_apply hn x, φ.symm_apply_apply] at h

@[simp]
theorem pushforwardVectorField_apply_apply (φ : M ≃ₘ⟮I, I'⟯ N)
    (V : (x : M) → TangentSpace I x) (x : M) :
    φ.pushforwardVectorField V (φ x) = mfderiv I I' φ x (V x) :=
  φ.pushforwardVectorField_apply_apply' (by simp) V x

@[simp]
theorem pushforwardVectorField_refl (V : (x : M) → TangentSpace I x) :
    (Diffeomorph.refl I M n).pushforwardVectorField V = V := by
  simp [pushforwardVectorField_def]

/-- Covariant functoriality of `pushforwardVectorField` under composition (`n ≠ 0`). -/
theorem pushforwardVectorField_trans' (φ : M ≃ₘ^n⟮I, I'⟯ N) (ψ : N ≃ₘ^n⟮I', I''⟯ P)
    (hn : n ≠ 0) (V : (x : M) → TangentSpace I x) :
    (φ.trans ψ).pushforwardVectorField V =
      ψ.pushforwardVectorField (φ.pushforwardVectorField V) := by
  ext z
  obtain ⟨x, rfl⟩ := EquivLike.surjective (φ.trans ψ) z
  rw [(φ.trans ψ).pushforwardVectorField_apply_apply' hn V x, coe_trans, Function.comp_apply,
    ψ.pushforwardVectorField_apply_apply' hn _ (φ x),
    φ.pushforwardVectorField_apply_apply' hn V x,
    mfderiv_comp_apply x (ψ.mdifferentiable hn (φ x)) (φ.mdifferentiable hn x) (V x)]

@[simp]
theorem pushforwardVectorField_trans (φ : M ≃ₘ⟮I, I'⟯ N) (ψ : N ≃ₘ⟮I', I''⟯ P)
    (V : (x : M) → TangentSpace I x) :
    (φ.trans ψ).pushforwardVectorField V =
      ψ.pushforwardVectorField (φ.pushforwardVectorField V) :=
  pushforwardVectorField_trans' φ ψ (by simp) V

end PointwisePushforward

end Diffeomorph

namespace PaperLib.Diffeomorph

section PointwisePushforwardPrime

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {n : ℕ∞ω}

/-- Left-inverse law for `pushforwardVectorField` along `φ.symm` (`n ≠ 0`). -/
theorem pushforwardVectorField_symm_pushforwardVectorField' (φ : M ≃ₘ^n⟮I, I'⟯ N) (hn : n ≠ 0)
    (V : (x : M) → TangentSpace I x) :
    φ.symm.pushforwardVectorField (φ.pushforwardVectorField V) = V := by
  rw [← _root_.Diffeomorph.pushforwardVectorField_trans' φ φ.symm hn V,
    _root_.Diffeomorph.self_trans_symm, _root_.Diffeomorph.pushforwardVectorField_refl]

/-- Right-inverse law for `pushforwardVectorField` along `φ.symm` (`n ≠ 0`). -/
theorem pushforwardVectorField_pushforwardVectorField_symm' (φ : M ≃ₘ^n⟮I, I'⟯ N) (hn : n ≠ 0)
    (W : (y : N) → TangentSpace I' y) :
    φ.pushforwardVectorField (φ.symm.pushforwardVectorField W) = W :=
  pushforwardVectorField_symm_pushforwardVectorField' φ.symm hn W

end PointwisePushforwardPrime

end PaperLib.Diffeomorph

namespace Diffeomorph

section PointwisePushforward

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners 𝕜 E'' H''}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]
  {m n : ℕ∞ω}

@[simp]
theorem pushforwardVectorField_symm_pushforwardVectorField (φ : M ≃ₘ⟮I, I'⟯ N)
    (V : (x : M) → TangentSpace I x) :
    φ.symm.pushforwardVectorField (φ.pushforwardVectorField V) = V :=
  PaperLib.Diffeomorph.pushforwardVectorField_symm_pushforwardVectorField' φ (by simp) V

@[simp]
theorem pushforwardVectorField_pushforwardVectorField_symm (φ : M ≃ₘ⟮I, I'⟯ N)
    (W : (y : N) → TangentSpace I' y) :
    φ.pushforwardVectorField (φ.symm.pushforwardVectorField W) = W :=
  φ.symm.pushforwardVectorField_symm_pushforwardVectorField W

@[simp]
theorem pushforwardVectorField_zero (φ : M ≃ₘ^n⟮I, I'⟯ N) :
    φ.pushforwardVectorField 0 = 0 := by
  simp [pushforwardVectorField_def]

@[simp]
theorem pushforwardVectorField_add (φ : M ≃ₘ^n⟮I, I'⟯ N)
    (V W : (x : M) → TangentSpace I x) :
    φ.pushforwardVectorField (V + W) =
      φ.pushforwardVectorField V + φ.pushforwardVectorField W := by
  simp [pushforwardVectorField_def, VectorField.mpullback_add]

@[simp]
theorem pushforwardVectorField_neg (φ : M ≃ₘ^n⟮I, I'⟯ N) (V : (x : M) → TangentSpace I x) :
    φ.pushforwardVectorField (-V) = -φ.pushforwardVectorField V := by
  simp [pushforwardVectorField_def, VectorField.mpullback_neg]

@[simp]
theorem pushforwardVectorField_sub (φ : M ≃ₘ^n⟮I, I'⟯ N)
    (V W : (x : M) → TangentSpace I x) :
    φ.pushforwardVectorField (V - W) =
      φ.pushforwardVectorField V - φ.pushforwardVectorField W := by
  rw [sub_eq_add_neg, pushforwardVectorField_add, pushforwardVectorField_neg, ← sub_eq_add_neg]

@[simp]
theorem pushforwardVectorField_smul (φ : M ≃ₘ^n⟮I, I'⟯ N) (c : 𝕜)
    (V : (x : M) → TangentSpace I x) :
    φ.pushforwardVectorField (c • V) = c • φ.pushforwardVectorField V := by
  simp [pushforwardVectorField_def, VectorField.mpullback_const_smul]

/-- Pushforward transports scalar multiplication by `f : M → 𝕜` to `(f ∘ φ.symm)`. -/
theorem pushforwardVectorField_fun_smul (φ : M ≃ₘ^n⟮I, I'⟯ N) (f : M → 𝕜)
    (V : (x : M) → TangentSpace I x) :
    φ.pushforwardVectorField (f • V) = (f ∘ φ.symm) • φ.pushforwardVectorField V := by
  simp [pushforwardVectorField_def, VectorField.mpullback_smul]

/-- In `TangentBundle I' N`, the section `y ↦ ⟨y, φ.pushforwardVectorField V y⟩` coincides with
`(tangentMap I I' φ) ∘ (T% V) ∘ φ.symm` whenever `n ≠ 0`. -/
theorem totalSpaceMk_pushforwardVectorField (φ : M ≃ₘ^n⟮I, I'⟯ N) (hn : n ≠ 0)
    (V : (x : M) → TangentSpace I x) (y : N) :
    (⟨y, φ.pushforwardVectorField V y⟩ : TangentBundle I' N) =
      tangentMap I I' φ ⟨φ.symm y, V (φ.symm y)⟩ :=
  (φ.symm.tangentMap_symm_mk hn y (V (φ.symm y))).symm

/-- Pushing forward a `C^m` vector field along a `C^n` diffeomorphism with `m + 1 ≤ n` yields a
`C^m` vector field on any `C^1` manifolds without Banach completeness assumptions. -/
theorem contMDiff_pushforwardVectorField [IsManifold I 1 M] [IsManifold I' 1 N]
    (φ : M ≃ₘ^n⟮I, I'⟯ N) {V : (x : M) → TangentSpace I x}
    (hV : ContMDiff I I.tangent m (T% V)) (hmn : m + 1 ≤ n) :
    ContMDiff I' I'.tangent m (T% (φ.pushforwardVectorField V)) := by
  have hn : n ≠ 0 := by rintro rfl; simp at hmn
  have heq : (T% (φ.pushforwardVectorField V)) = (tangentMap I I' φ) ∘ (T% V) ∘ φ.symm :=
    funext (φ.totalSpaceMk_pushforwardVectorField hn V)
  rw [heq]
  exact (φ.contMDiff.contMDiff_tangentMap hmn).comp
    (hV.comp (φ.symm.contMDiff.of_le (le_self_add.trans hmn)))

/-- Pushing forward a smooth (`C^∞`) vector field along a `C^∞` diffeomorphism preserves
smoothness. -/
theorem contMDiff_infty_pushforwardVectorField [IsManifold I ∞ M] [IsManifold I' ∞ N]
    (φ : M ≃ₘ⟮I, I'⟯ N) {V : (x : M) → TangentSpace I x}
    (hV : ContMDiff I I.tangent ∞ (T% V)) :
    ContMDiff I' I'.tangent ∞ (T% (φ.pushforwardVectorField V)) :=
  φ.contMDiff_pushforwardVectorField hV (by simp)

end PointwisePushforward

/-! ### 2. Bundled Smooth Section Pushforward -/

section SmoothSectionPushforward

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners 𝕜 E'' H''}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P] [IsManifold I'' ∞ P]

/-- Pushforward of a bundled smooth vector field along a `C^∞` diffeomorphism `φ`. -/
noncomputable def pushforwardSmoothVectorField (φ : M ≃ₘ⟮I, I'⟯ N)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Cₛ^∞⟮I'; E', (TangentSpace I' : N → Type _)⟯ :=
  ⟨φ.pushforwardVectorField V, φ.contMDiff_infty_pushforwardVectorField V.contMDiff⟩

/-- Unapplied coercion of `Diffeomorph.pushforwardSmoothVectorField` to a raw vector field. -/
theorem coe_pushforwardSmoothVectorField (φ : M ≃ₘ⟮I, I'⟯ N)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ⇑(φ.pushforwardSmoothVectorField V) = φ.pushforwardVectorField V := by rfl

@[simp]
theorem pushforwardSmoothVectorField_apply (φ : M ≃ₘ⟮I, I'⟯ N)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (y : N) :
    φ.pushforwardSmoothVectorField V y = φ.pushforwardVectorField V y := by rfl

/-- Evaluating `φ.pushforwardSmoothVectorField V` at `φ x` gives `mfderiv I I' φ x (V x)`. -/
theorem pushforwardSmoothVectorField_apply_apply (φ : M ≃ₘ⟮I, I'⟯ N)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    φ.pushforwardSmoothVectorField V (φ x) = mfderiv I I' φ x (V x) := by simp

@[simp]
theorem pushforwardSmoothVectorField_refl
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (Diffeomorph.refl I M ∞).pushforwardSmoothVectorField V = V := by ext x; simp

@[simp]
theorem pushforwardSmoothVectorField_trans (φ : M ≃ₘ⟮I, I'⟯ N) (ψ : N ≃ₘ⟮I', I''⟯ P)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (φ.trans ψ).pushforwardSmoothVectorField V =
      ψ.pushforwardSmoothVectorField (φ.pushforwardSmoothVectorField V) := by
  ext z; simp [coe_pushforwardSmoothVectorField]

@[simp]
theorem pushforwardSmoothVectorField_symm_apply (φ : M ≃ₘ⟮I, I'⟯ N)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    φ.symm.pushforwardSmoothVectorField (φ.pushforwardSmoothVectorField V) = V := by
  rw [← pushforwardSmoothVectorField_trans, self_trans_symm, pushforwardSmoothVectorField_refl]

@[simp]
theorem pushforwardSmoothVectorField_apply_symm (φ : M ≃ₘ⟮I, I'⟯ N)
    (W : Cₛ^∞⟮I'; E', (TangentSpace I' : N → Type _)⟯) :
    φ.pushforwardSmoothVectorField (φ.symm.pushforwardSmoothVectorField W) = W :=
  φ.symm.pushforwardSmoothVectorField_symm_apply W

/-- The `𝕜`-linear equivalence between spaces of smooth vector fields induced by pushforward along
a `C^∞` diffeomorphism `φ : M ≃ₘ⟮I, I'⟯ N`. -/
noncomputable def pushforwardSmoothVectorFieldLinearEquiv (φ : M ≃ₘ⟮I, I'⟯ N) :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ ≃ₗ[𝕜]
      Cₛ^∞⟮I'; E', (TangentSpace I' : N → Type _)⟯ where
  toFun := φ.pushforwardSmoothVectorField
  invFun := φ.symm.pushforwardSmoothVectorField
  map_add' V W := by ext y; simp
  map_smul' c V := by ext y; simp
  left_inv := φ.pushforwardSmoothVectorField_symm_apply
  right_inv := φ.pushforwardSmoothVectorField_apply_symm

@[simp]
theorem pushforwardSmoothVectorFieldLinearEquiv_apply (φ : M ≃ₘ⟮I, I'⟯ N)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    φ.pushforwardSmoothVectorFieldLinearEquiv V = φ.pushforwardSmoothVectorField V := by rfl

@[simp]
theorem pushforwardSmoothVectorFieldLinearEquiv_refl :
    (Diffeomorph.refl I M ∞).pushforwardSmoothVectorFieldLinearEquiv =
      LinearEquiv.refl 𝕜 Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := by ext V x; simp

@[simp]
theorem pushforwardSmoothVectorFieldLinearEquiv_trans (φ : M ≃ₘ⟮I, I'⟯ N) (ψ : N ≃ₘ⟮I', I''⟯ P) :
    (φ.trans ψ).pushforwardSmoothVectorFieldLinearEquiv =
      φ.pushforwardSmoothVectorFieldLinearEquiv.trans
        ψ.pushforwardSmoothVectorFieldLinearEquiv := by ext V z; simp

@[simp]
theorem pushforwardSmoothVectorFieldLinearEquiv_symm (φ : M ≃ₘ⟮I, I'⟯ N) :
    φ.pushforwardSmoothVectorFieldLinearEquiv.symm =
      φ.symm.pushforwardSmoothVectorFieldLinearEquiv := by ext V x; rfl

end SmoothSectionPushforward

/-! ### 3. Smooth Group-Element Evaluation, Integral Curves, and Linear Diffeomorphisms -/

section ConstSmulAndIntegralCurves

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M]

@[simp]
theorem pushforwardVectorField_constSmul_apply_smul
    (g : G) (V : (x : M) → TangentSpace I x) (x : M) :
    (Diffeomorph.constSmul I ∞ g).pushforwardVectorField V (g • x) =
      mfderiv I I (g • ·) x (V x) := by
  have h := (Diffeomorph.constSmul I ∞ g).pushforwardVectorField_apply_apply V x
  rwa [Diffeomorph.constSmul_apply, Diffeomorph.coe_constSmul] at h

@[simp]
theorem mfderiv_inv_smul_pushforwardVectorField_constSmul
    (g : G) (V : (x : M) → TangentSpace I x) (x : M) :
    mfderiv I I (g⁻¹ • ·) x ((Diffeomorph.constSmul I ∞ g).pushforwardVectorField V x) =
      V (g⁻¹ • x) := by
  have h := (Diffeomorph.constSmul I ∞ g).mfderiv_symm_pushforwardVectorField V x
  rwa [Diffeomorph.constSmul_symm_apply, Diffeomorph.coe_constSmul_symm] at h

end ConstSmulAndIntegralCurves

section IntegralCurveEquivariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {n : ℕ∞ω}

/-- For a `C^n` diffeomorphism `φ` (`n ≠ 0`), `φ ∘ γ` is an integral curve of
`φ.pushforwardVectorField V` on `s` if and only if `γ` is an integral curve of `V` on `s`. -/
theorem isMIntegralCurveOn_comp_iff' (φ : M ≃ₘ^n⟮I, I'⟯ N) (hn : n ≠ 0)
    {γ : ℝ → M} {V : (x : M) → TangentSpace I x} {s : Set ℝ} :
    IsMIntegralCurveOn (φ ∘ γ) (φ.pushforwardVectorField V) s ↔ IsMIntegralCurveOn γ V s :=
  φ.isMIntegralCurveOn_comp_iff hn fun x ↦ (φ.pushforwardVectorField_apply_apply' hn V x).symm

@[simp]
theorem isMIntegralCurveAt_comp_iff (φ : M ≃ₘ⟮I, I'⟯ N)
    {γ : ℝ → M} {V : (x : M) → TangentSpace I x} {t₀ : ℝ} :
    IsMIntegralCurveAt (φ ∘ γ) (φ.pushforwardVectorField V) t₀ ↔ IsMIntegralCurveAt γ V t₀ := by
  simp only [isMIntegralCurveAt_iff, φ.isMIntegralCurveOn_comp_iff' (by simp)]

@[simp]
theorem isMIntegralCurve_comp_iff (φ : M ≃ₘ⟮I, I'⟯ N)
    {γ : ℝ → M} {V : (x : M) → TangentSpace I x} :
    IsMIntegralCurve (φ ∘ γ) (φ.pushforwardVectorField V) ↔ IsMIntegralCurve γ V := by
  rw [isMIntegralCurve_iff_isMIntegralCurveOn, isMIntegralCurve_iff_isMIntegralCurveOn,
    φ.isMIntegralCurveOn_comp_iff' (by simp)]

end IntegralCurveEquivariance

section LinearDiffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']

/-- Along `e.toDiffeomorph : E ≃ₘ[𝕜] E'` for `e : E ≃L[𝕜] E'`, vector-field pushforward sends `V`
at `y` to `e (V (e.symm y))` under the canonical model-space tangent identifications. -/
theorem pushforwardVectorField_toDiffeomorph (e : E ≃L[𝕜] E')
    (V : (x : E) → TangentSpace 𝓘(𝕜, E) x) (y : E') :
    NormedSpace.fromTangentSpace (𝕜 := 𝕜) y (e.toDiffeomorph.pushforwardVectorField V y) =
      e (NormedSpace.fromTangentSpace (𝕜 := 𝕜) (e.symm y) (V (e.symm y))) := by
  have hy : y = e.toDiffeomorph (e.symm y) := (e.apply_symm_apply y).symm
  conv_lhs => rw [hy]
  rw [e.toDiffeomorph.pushforwardVectorField_apply_apply V (e.symm y)]
  change (mvfderiv 𝓘(𝕜, E) e.toDiffeomorph (e.symm y)) (V (e.symm y)) = _
  rw [TauCeti.mvfderiv_eq_fderiv_apply, ContinuousLinearEquiv.coe_toDiffeomorph, e.fderiv]
  exact congrArg e (NormedSpace.fromTangentSpace_apply (𝕜 := 𝕜) (e.symm y) (V (e.symm y))).symm

end LinearDiffeomorph

end Diffeomorph

namespace Manifold

/-! ### 4. Linear Group Representation on Smooth Vector Fields and Euclidean Realization -/

section GroupRepresentation

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H]

/-- Linear representation of a group `G` acting smoothly on a `C^∞` manifold `M` on the space
`Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯` of bundled smooth vector fields, defined by
diffeomorphism pushforward along `Diffeomorph.constSmul I ∞ g`. -/
noncomputable def vectorFieldPushforwardRep
    (I : ModelWithCorners 𝕜 E H) (G M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M] :
    Representation 𝕜 G Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ where
  toFun g := (Diffeomorph.constSmul I ∞ g).pushforwardSmoothVectorFieldLinearEquiv.toLinearMap
  map_one' := by ext V x; simp
  map_mul' g h := by ext V x; simp [Diffeomorph.constSmul_mul]

variable {I : ModelWithCorners 𝕜 E H} {G M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M]

/-- Unapplied characterization of `Manifold.vectorFieldPushforwardRep` via
`Diffeomorph.pushforwardSmoothVectorField`. -/
theorem vectorFieldPushforwardRep_def (g : G)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    vectorFieldPushforwardRep I G M g V =
      (Diffeomorph.constSmul I ∞ g).pushforwardSmoothVectorField V := by rfl

@[simp]
theorem vectorFieldPushforwardRep_apply (g : G)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    vectorFieldPushforwardRep I G M g V x =
      (Diffeomorph.constSmul I ∞ g).pushforwardVectorField V x := by rfl

/-- Evaluating `Manifold.vectorFieldPushforwardRep I G M g V` at `g • x` yields
`mfderiv I I (g • ·) x (V x)`. -/
theorem vectorFieldPushforwardRep_apply_smul (g : G)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    vectorFieldPushforwardRep I G M g V (g • x) = mfderiv I I (g • ·) x (V x) := by simp

/-- Applying `mfderiv I I (g⁻¹ • ·) x` to `Manifold.vectorFieldPushforwardRep I G M g V x`
recovers `V (g⁻¹ • x)`. -/
theorem mfderiv_inv_smul_vectorFieldPushforwardRep_apply (g : G)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    mfderiv I I (g⁻¹ • ·) x (vectorFieldPushforwardRep I G M g V x) = V (g⁻¹ • x) := by simp

/-- Acting by `g` and then `g⁻¹` via `Manifold.vectorFieldPushforwardRep` returns `V`. -/
theorem vectorFieldPushforwardRep_inv_apply_apply (g : G)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    vectorFieldPushforwardRep I G M g⁻¹ (vectorFieldPushforwardRep I G M g V) = V := by simp

/-- Acting by `g⁻¹` and then `g` via `Manifold.vectorFieldPushforwardRep` returns `V`. -/
theorem vectorFieldPushforwardRep_apply_inv_apply (g : G)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    vectorFieldPushforwardRep I G M g (vectorFieldPushforwardRep I G M g⁻¹ V) = V := by simp

end GroupRepresentation

section GroupIntegralCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M]

@[simp]
theorem isMIntegralCurveOn_smul_comp_iff
    (g : G) {γ : ℝ → M} {V : (x : M) → TangentSpace I x} {s : Set ℝ} :
    IsMIntegralCurveOn ((g • ·) ∘ γ)
      ((Diffeomorph.constSmul I ∞ g).pushforwardVectorField V) s ↔
      IsMIntegralCurveOn γ V s := by
  rw [← Diffeomorph.coe_constSmul (I := I) (n := ∞) g]
  exact (Diffeomorph.constSmul I ∞ g).isMIntegralCurveOn_comp_iff' (by simp)

@[simp]
theorem isMIntegralCurve_smul_comp_iff
    (g : G) {γ : ℝ → M} {V : (x : M) → TangentSpace I x} :
    IsMIntegralCurve ((g • ·) ∘ γ) ((Diffeomorph.constSmul I ∞ g).pushforwardVectorField V) ↔
      IsMIntegralCurve γ V := by
  rw [← Diffeomorph.coe_constSmul (I := I) (n := ∞) g]
  exact (Diffeomorph.constSmul I ∞ g).isMIntegralCurve_comp_iff

/-- Integral curve equivariance on `s` under `Manifold.vectorFieldPushforwardRep`. -/
theorem isMIntegralCurveOn_vectorFieldPushforwardRep_iff [IsManifold I ∞ M]
    (g : G) {γ : ℝ → M} {V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} {s : Set ℝ} :
    IsMIntegralCurveOn ((g • ·) ∘ γ) (vectorFieldPushforwardRep I G M g V) s ↔
      IsMIntegralCurveOn γ V s :=
  isMIntegralCurveOn_smul_comp_iff g

/-- Global integral curve equivariance under `Manifold.vectorFieldPushforwardRep`. -/
theorem isMIntegralCurve_vectorFieldPushforwardRep_iff [IsManifold I ∞ M]
    (g : G) {γ : ℝ → M} {V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} :
    IsMIntegralCurve ((g • ·) ∘ γ) (vectorFieldPushforwardRep I G M g V) ↔
      IsMIntegralCurve γ V :=
  isMIntegralCurve_smul_comp_iff g

end GroupIntegralCurves

section EuclideanSanity

/-- Non-degenerate realization on `EuclideanSpace ℝ (Fin (d + 1))`: pushing forward a constant
vector field `v₀` along `e.toDiffeomorph` for any continuous linear equivalence `e` yields `e v₀`,
maps the integral curve `t ↦ x₀ + t • v₀` to the global integral curve `t ↦ e x₀ + t • e v₀`, and
acts nontrivially under antipodal reflection on the first standard basis vector. -/
theorem euclidean_pushforwardVectorField_and_integralCurve (d : ℕ)
    (e : EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (x₀ v₀ : EuclideanSpace ℝ (Fin (d + 1))) :
    let E := EuclideanSpace ℝ (Fin (d + 1))
    let V : (x : E) → TangentSpace 𝓘(ℝ, E) x :=
      fun x ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v₀
    let negCLE : E ≃L[ℝ] E :=
      { LinearEquiv.neg ℝ with
        continuous_toFun := continuous_neg
        continuous_invFun := continuous_neg }
    (∀ y : E,
      NormedSpace.fromTangentSpace (𝕜 := ℝ) y (e.toDiffeomorph.pushforwardVectorField V y) =
        e v₀) ∧
    IsMIntegralCurve (fun t : ℝ ↦ e x₀ + t • e v₀)
      (e.toDiffeomorph.pushforwardVectorField V) ∧
    NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : E)
      (negCLE.toDiffeomorph.pushforwardVectorField
        (fun x ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (EuclideanSpace.single 0 1))
        0) ≠
      EuclideanSpace.single 0 1 := by
  intro E V negCLE
  refine ⟨fun y ↦ ?_, ?_, ?_⟩
  -- Step 1: Constant vector field pushes forward to `e v₀`.
  · rw [Diffeomorph.pushforwardVectorField_toDiffeomorph e V y]
    simp [V]
  -- Step 2: Pushforward maps the affine integral curve `x₀ + t • v₀` to `e x₀ + t • e v₀`.
  · have hγ : IsMIntegralCurve (fun t : ℝ ↦ x₀ + t • v₀) V := by
      rw [isMIntegralCurve_iff_isMIntegralCurveOn, TauCeti.isMIntegralCurveOn_iff_isIntegralCurveOn]
      intro t _
      have hlin : HasDerivAt (fun s : ℝ ↦ x₀ + s • v₀) v₀ t := by
        simpa [one_smul] using ((hasDerivAt_id t).smul_const v₀).const_add x₀
      exact hlin.hasDerivWithinAt.congr_deriv
        (NormedSpace.fromTangentSpace_symm_apply (𝕜 := ℝ) (x₀ + t • v₀) v₀).symm
    have heγ : (e.toDiffeomorph ∘ fun t : ℝ ↦ x₀ + t • v₀) = fun t : ℝ ↦ e x₀ + t • e v₀ := by
      funext t; simp [map_add, map_smul]
    rw [← heγ, e.toDiffeomorph.isMIntegralCurve_comp_iff]
    exact hγ
  -- Step 3: Antipodal reflection reverses the first standard basis vector at `0`.
  · rw [Diffeomorph.pushforwardVectorField_toDiffeomorph, ContinuousLinearEquiv.apply_symm_apply]
    intro h
    have hneg : negCLE (EuclideanSpace.single 0 1) = -EuclideanSpace.single 0 1 := rfl
    rw [hneg] at h
    have h0 := congrArg (fun w : E ↦ w 0) h
    simp at h0
    linarith

end EuclideanSanity

end Manifold
