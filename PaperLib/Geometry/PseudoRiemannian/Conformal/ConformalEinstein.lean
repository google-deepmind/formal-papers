module

public import PaperLib.Geometry.PseudoRiemannian.Conformal.ConformalChange
public import PaperLib.Geometry.PseudoRiemannian.Conformal.LorentzianProduct
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Restriction

import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.DifferentialForm.Poincare
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Opens
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Gover–Nurowski Conformal Einstein Tensor and Local Characterization Theorem

Smooth conformal pseudo-Riemannian characterization of four-dimensional metrics of arbitrary
signature locally conformally related to an Einstein metric where `weylScalar ≠ 0`, proved under
standard Lean axioms without `[RiemannianBundle]`: nowhere-vanishing rescalings
`conformalScaleNeZero`, open-submanifold curvature transport (`restrictOpenTangentSpace`), the
Gover–Nurowski 1-form `goverNurowskiForm` and conformal Einstein tensor `goverNurowskiTensor`,
their 4D conformal transformation laws (`Λ_{g₀} = Λ_g - Υ` and `E_{g₀} = E_g`), the local and
global Gover–Nurowski characterization theorems, and 4D Lorentzian `AdS₂ × H²` witnesses.

## Formalization notes

None.

## References

* A. García-Parrado, *An ideal conformally covariant characterization of the Kerr conformal
  structure*, arXiv:2308.04783 (2023) (source licensed under CC BY 4.0).
-/

public section

open Bundle CovariantDerivative FiberBundle Filter LinearMap.BilinForm Manifold
open Riemannian.Tensor Set TopologicalSpace VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace PseudoRiemannian.Conformal
open TauCeti.Manifold.ContMDiffNondegenerateMetric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- If `Θ : M → ℝ` is smooth (`C^∞`) and nowhere-vanishing, then `|Θ|` is smooth (`C^∞`). -/
theorem contMDiff_abs_of_ne_zero {Θ : M → ℝ} (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ)
    (hΘ_ne : ∀ x, Θ x ≠ 0) : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ |Θ y|) := fun x ↦ by
  rcases lt_or_gt_of_ne (hΘ_ne x) with hneg | hpos
  · exact (hΘ.neg x).congr_of_eventuallyEq <| eventually_of_mem
      ((isOpen_lt hΘ.continuous continuous_const).mem_nhds hneg) fun _ hy ↦ abs_of_neg hy
  · exact (hΘ x).congr_of_eventuallyEq <| eventually_of_mem
      ((isOpen_lt continuous_const hΘ.continuous).mem_nhds hpos) fun _ hy ↦ abs_of_pos hy

/-- Replacing a smooth nowhere-vanishing function `Θ` by `|Θ|` leaves `logDerivForm` unchanged. -/
theorem logDerivForm_abs_eq {Θ : M → ℝ} (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ)
    (hΘ_ne : ∀ x, Θ x ≠ 0) (x : M) :
    logDerivForm (I := I) (fun y ↦ |Θ y|) x = logDerivForm (I := I) Θ x := by
  have habs := (contMDiff_abs_of_ne_zero hΘ hΘ_ne x).mdifferentiableAt (by simp)
  have hlog : (fun y ↦ Real.log |Θ y|) = fun y ↦ Real.log (Θ y) := by ext y; simp
  rw [logDerivForm_eq_mvfderiv_log habs (abs_ne_zero.mpr (hΘ_ne x)), hlog,
    ← logDerivForm_eq_mvfderiv_log ((hΘ x).mdifferentiableAt (by simp)) (hΘ_ne x)]
end PseudoRiemannian.Conformal

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric
/-! ### 1. Nowhere-Vanishing Conformal Rescalings ($\Theta \neq 0$) -/
section ConformalScaleNeZero
open PseudoRiemannian.Conformal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable [IsManifold I ∞ M]

/-- The **conformally rescaled nondegenerate metric** `g = Θ^2 g₀` for smooth `Θ ≠ 0`. -/
@[expose] def conformalScaleNeZero (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M))
    (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ x, Θ x ≠ 0) :
    ContMDiffNondegenerateMetric (I := I) (M := M) :=
  g₀.conformalScale (fun y ↦ |Θ y|) (contMDiff_abs_of_ne_zero hΘ hΘ_ne)
    (fun y ↦ abs_pos.mpr (hΘ_ne y))

theorem conformalScaleNeZero_def (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M))
    (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ x, Θ x ≠ 0) :
    g₀.conformalScaleNeZero Θ hΘ hΘ_ne =
      g₀.conformalScale (fun y ↦ |Θ y|) (contMDiff_abs_of_ne_zero hΘ hΘ_ne)
        (fun y ↦ abs_pos.mpr (hΘ_ne y)) := by rfl

@[simp, grind =]
theorem conformalScaleNeZero_apply (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M))
    (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ x, Θ x ≠ 0)
    (x : M) (u v : TangentSpace I x) :
    g₀.conformalScaleNeZero Θ hΘ hΘ_ne x u v = Θ x ^ 2 * g₀ x u v := by
  rw [conformalScaleNeZero_def, conformalScale_apply, sq_abs]

/-- When `Θ > 0`, `conformalScaleNeZero` agrees with `conformalScale`. -/
@[simp] theorem conformalScaleNeZero_eq_conformalScale
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M))
    (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ x, 0 < Θ x) :
    g₀.conformalScaleNeZero Θ hΘ (fun x ↦ (hΘ_pos x).ne') =
      g₀.conformalScale Θ hΘ hΘ_pos := by ext x u v; simp

/-- Rescaling by `1` acts as the identity. -/
theorem conformalScaleNeZero_one (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    g₀.conformalScaleNeZero (fun _ ↦ 1) contMDiff_const (fun _ ↦ one_ne_zero) = g₀ := by
  ext x u v; simp

/-- Rescaling `Θ^2 g₀` by `Θ⁻¹` recovers `g₀`. -/
theorem conformalScaleNeZero_inv (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M))
    (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ x, Θ x ≠ 0) :
    (g₀.conformalScaleNeZero Θ hΘ hΘ_ne).conformalScaleNeZero (fun x ↦ (Θ x)⁻¹)
      (hΘ.inv₀ hΘ_ne) (fun x ↦ inv_ne_zero (hΘ_ne x)) = g₀ := by
  ext x u v
  simp only [conformalScaleNeZero_apply, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero 2 (hΘ_ne x))]

section FiniteDimConformalNeZero

variable [FiniteDimensional ℝ E] (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- Musical sharp under `conformalScaleNeZero`: `(Θ^2 g₀)♯ = (Θ^2)⁻¹ • g₀♯`. -/
@[simp, grind =] theorem sharp_conformalScaleNeZero (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ)
    (hΘ_ne : ∀ x, Θ x ≠ 0) (x : M) (φ : Module.Dual ℝ (TangentSpace I x)) :
    (g₀.conformalScaleNeZero Θ hΘ hΘ_ne).sharp x φ = (Θ x ^ 2)⁻¹ • g₀.sharp x φ := by
  rw [conformalScaleNeZero_def, sharp_conformalScale, sq_abs]

/-- Conformal transformation of the Levi-Civita connection under `conformalScaleNeZero`. -/
theorem leviCivitaConnection_of_conformalScaleNeZero (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ)
    (hΘ_ne : ∀ x, Θ x ≠ 0) {Y : Π x : M, TangentSpace I x} {x : M} (hY : MDiffAt (T% Y) x)
    (v : TangentSpace I x) :
    g₀.leviCivitaConnection Y x v =
      (g₀.conformalScaleNeZero Θ hΘ hΘ_ne).weylConnection (logDerivForm (I := I) Θ) Y x v := by
  simpa only [conformalScaleNeZero_def, funext (logDerivForm_abs_eq hΘ hΘ_ne)] using
    g₀.leviCivitaConnection_of_conformalScale (fun y ↦ |Θ y|)
      (contMDiff_abs_of_ne_zero hΘ hΘ_ne) (fun y ↦ abs_pos.mpr (hΘ_ne y)) hY v

/-- Conformal transformation of the induced 1-form connection under `conformalScaleNeZero`. -/
theorem hom_trivial_of_conformalScaleNeZero (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ)
    (hΘ_ne : ∀ x, Θ x ≠ 0) {α : (x : M) → TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hα : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y (α y)) x) (v w : TangentSpace I x) :
    g₀.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) α x v w =
      (g₀.conformalScaleNeZero Θ hΘ hΘ_ne).leviCivitaConnection.hom
          (CovariantDerivative.trivial ℝ) α x v w +
        α x ((g₀.conformalScaleNeZero Θ hΘ hΘ_ne).conformalTransitionTensor
          (logDerivForm (I := I) Θ) x v w) := by
  simpa only [conformalScaleNeZero_def, funext (logDerivForm_abs_eq hΘ hΘ_ne)] using
    g₀.hom_trivial_of_conformalScale (fun y ↦ |Θ y|)
      (contMDiff_abs_of_ne_zero hΘ hΘ_ne) (fun y ↦ abs_pos.mpr (hΘ_ne y)) hα v w

section HausdorffConformalNeZero

variable [T2Space M]

/-- Conformal transformation law of the Schouten tensor (`3 ≤ dim E`) for nowhere-vanishing `Θ`. -/
theorem schoutenTensor_conformalScaleNeZero (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ)
    (hΘ_ne : ∀ x, Θ x ≠ 0) (hn : 3 ≤ Module.finrank ℝ E) (x : M) (u v : TangentSpace I x) :
    let g := g₀.conformalScaleNeZero Θ hΘ hΘ_ne
    let Υ := logDerivForm (I := I) Θ
    g.schoutenTensor g.leviCivitaConnection x u v =
      g₀.schoutenTensor g₀.leviCivitaConnection x u v - Υ x u * Υ x v +
        (1 / 2 : ℝ) * g x (g.sharp x (Υ x)) (g.sharp x (Υ x)) * g x u v -
        g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) Υ x v u := by
  intro g Υ
  simpa only [g, Υ, conformalScaleNeZero_def, funext (logDerivForm_abs_eq hΘ hΘ_ne)] using
    g₀.schoutenTensor_conformalScale (fun y ↦ |Θ y|)
      (contMDiff_abs_of_ne_zero hΘ hΘ_ne) (fun y ↦ abs_pos.mpr (hΘ_ne y)) hn x u v

/-- Conformal scaling law of the `(0, 4)` Weyl tensor (`dim E ≠ 2`) for nowhere-vanishing `Θ`. -/
theorem weylTensor_conformalScaleNeZero (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ)
    (hΘ_ne : ∀ x, Θ x ≠ 0) (hn : Module.finrank ℝ E ≠ 2) (x : M) :
    let g := g₀.conformalScaleNeZero Θ hΘ hΘ_ne
    g.weylTensor g.leviCivitaConnection x =
      (Θ x ^ 2) • g₀.weylTensor g₀.leviCivitaConnection x := by
  intro g
  simpa only [g, conformalScaleNeZero_def, sq_abs] using
    g₀.weylTensor_conformalScale (fun y ↦ |Θ y|)
      (contMDiff_abs_of_ne_zero hΘ hΘ_ne) (fun y ↦ abs_pos.mpr (hΘ_ne y)) hn x

/-- Pointwise evaluation of `weylTensor_conformalScaleNeZero`. -/
theorem weylTensor_conformalScaleNeZero_apply (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ)
    (hΘ_ne : ∀ x, Θ x ≠ 0) (hn : Module.finrank ℝ E ≠ 2) (x : M)
    (u v w z : TangentSpace I x) :
    (g₀.conformalScaleNeZero Θ hΘ hΘ_ne).weylTensor
        (g₀.conformalScaleNeZero Θ hΘ hΘ_ne).leviCivitaConnection x u v w z =
      Θ x ^ 2 * g₀.weylTensor g₀.leviCivitaConnection x u v w z := by
  simpa only [LinearMap.smul_apply, smul_eq_mul] using
    congr($(g₀.weylTensor_conformalScaleNeZero Θ hΘ hΘ_ne hn x) u v w z)

/-- Conformal invariance of `weylEndo` (`dim E ≠ 2`) for nowhere-vanishing `Θ`. -/
theorem weylEndo_conformalScaleNeZero (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ)
    (hΘ_ne : ∀ x, Θ x ≠ 0) (hn : Module.finrank ℝ E ≠ 2) (x : M) :
    g₀.weylEndo g₀.leviCivitaConnection x =
      (g₀.conformalScaleNeZero Θ hΘ hΘ_ne).weylEndo
        (g₀.conformalScaleNeZero Θ hΘ hΘ_ne).leviCivitaConnection x := by
  simpa only [conformalScaleNeZero_def] using
    g₀.weylEndo_conformalScale (fun y ↦ |Θ y|)
      (contMDiff_abs_of_ne_zero hΘ hΘ_ne) (fun y ↦ abs_pos.mpr (hΘ_ne y)) hn x

/-- Conformal scaling law of `weylScalar` (`dim E ≠ 2`) for nowhere-vanishing `Θ`. -/
theorem weylScalar_conformalScaleNeZero (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ)
    (hΘ_ne : ∀ x, Θ x ≠ 0) (hn : Module.finrank ℝ E ≠ 2) (x : M) :
    g₀.weylScalar x = Θ x ^ 4 * (g₀.conformalScaleNeZero Θ hΘ hΘ_ne).weylScalar x := by
  have hp4 : |Θ x| ^ 4 = Θ x ^ 4 := by
    calc |Θ x| ^ 4 = (|Θ x| ^ 2) ^ 2 := by ring
      _ = (Θ x ^ 2) ^ 2 := by rw [sq_abs]
      _ = Θ x ^ 4 := by ring
  simpa only [conformalScaleNeZero_def, hp4] using
    g₀.weylScalar_conformalScale (fun y ↦ |Θ y|)
      (contMDiff_abs_of_ne_zero hΘ hΘ_ne) (fun y ↦ abs_pos.mpr (hΘ_ne y)) hn x

/-- Conformal transformation law of the Cotton tensor (`3 ≤ dim E`) for nowhere-vanishing `Θ`. -/
theorem cottonTensor_conformalScaleNeZero (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ)
    (hΘ_ne : ∀ x, Θ x ≠ 0) (hn : 3 ≤ Module.finrank ℝ E) (x : M) (a e b : TangentSpace I x) :
    let g := g₀.conformalScaleNeZero Θ hΘ hΘ_ne
    let Υ := logDerivForm (I := I) Θ
    g₀.cottonTensor g₀.leviCivitaConnection x a e b =
      g.cottonTensor g.leviCivitaConnection x a e b -
        g.weylTensor g.leviCivitaConnection x a (g.sharp x (Υ x)) b e := by
  intro g Υ
  simpa only [g, Υ, conformalScaleNeZero_def, funext (logDerivForm_abs_eq hΘ hΘ_ne)] using
    g₀.cottonTensor_conformalScale (fun y ↦ |Θ y|)
      (contMDiff_abs_of_ne_zero hΘ hΘ_ne) (fun y ↦ abs_pos.mpr (hΘ_ne y)) hn x a e b

end HausdorffConformalNeZero
end FiniteDimConformalNeZero
end ConformalScaleNeZero

/-! ### 2. Open-Submanifold Curvature Transport -/

section OpenRestriction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private lemma mdifferentiableAt_restrictOpen_form_iff (U : Opens M)
    (α : (z : M) → TangentSpace I z →L[ℝ] ℝ) (x : U) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
        (fun y : U ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y
          ((α (y : M)).comp (tangentSpaceOpenEquiv (I := I) y).toContinuousLinearMap)) x ↔
      MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
        (fun z : M ↦ TotalSpace.mk' (E →L[ℝ] ℝ) z (α z)) (x : M) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  let sU : U → TauCeti.CotangentBundle I U := fun y ↦
    TotalSpace.mk' (E →L[ℝ] ℝ) y
      ((α (y : M)).comp (tangentSpaceOpenEquiv (I := I) y).toContinuousLinearMap)
  let sM : M → TauCeti.CotangentBundle I M := fun z ↦ TotalSpace.mk' (E →L[ℝ] ℝ) z (α z)
  have hcomp : sM ∘ (Subtype.val : U → M) =
      (Subtype.val : TauCeti.CotangentBundle.overOpen (I := I) U → _) ∘
        (TauCeti.CotangentBundle.restrictOpen (I := I) U ∘ sU) := by
    funext y
    simp only [Function.comp_apply, TauCeti.CotangentBundle.coe_restrictOpen]
    refine TauCeti.CotangentBundle.ext
      (TauCeti.CotangentBundle.proj_openInclusion U (sU y)).symm fun v ↦ ?_
    rw [TauCeti.CotangentBundle.openInclusion_snd_apply]
    exact (congrArg (α y.val) ((tangentSpaceOpenEquiv (I := I) y).apply_symm_apply v)).symm
  refine ⟨fun hU ↦ ?_, fun hM ↦ ?_⟩
  · have h2 := (TauCeti.Manifold.mdifferentiableAt_subtype_val_comp_iff).mpr
      (((TauCeti.CotangentBundle.restrictOpen (I := I) U).contMDiff.mdifferentiable
        (by simp) _).comp x hU)
    rw [← hcomp] at h2
    exact (TauCeti.Manifold.mdifferentiableAt_comp_subtype_val_iff).mp h2
  · have h1 := (TauCeti.Manifold.mdifferentiableAt_comp_subtype_val_iff).mpr hM
    rw [hcomp] at h1
    exact (((TauCeti.CotangentBundle.restrictOpen (I := I) U).symm.contMDiff.mdifferentiable
      (by simp) _).comp x ((TauCeti.Manifold.mdifferentiableAt_subtype_val_comp_iff).mp h1))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun y ↦
        ((TauCeti.CotangentBundle.restrictOpen (I := I) U).symm_apply_apply (sU y)).symm)

private lemma dualBasis_restrictOpenTangentSpace {ι : Type*} [Finite ι] [DecidableEq ι]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (U : Opens M)
    (x : U) (b : Module.Basis ι ℝ (TangentSpace I x)) (i : ι) :
    tangentSpaceOpenEquiv (I := I) x
        (((g.restrictOpenTangentSpace U x).toBilinForm.dualBasis
          ((g.restrictOpenTangentSpace U).nondegenerate x) b) i) =
      ((g (x : M)).toBilinForm.dualBasis (g.nondegenerate (x : M))
        (b.map (tangentSpaceOpenEquiv (I := I) x).toLinearEquiv)) i := by
  let _ := Fintype.ofFinite ι
  let τ := tangentSpaceOpenEquiv (I := I) x
  refine congrFun (((LinearMap.BilinForm.dualBasis_eq_iff (g.nondegenerate (x : M))
    (b.map τ.toLinearEquiv) (fun j ↦ τ (((g.restrictOpenTangentSpace U x).toBilinForm.dualBasis
      ((g.restrictOpenTangentSpace U).nondegenerate x) b) j))).2 fun j k ↦ ?_).symm) i
  rw [ContinuousLinearMap.toBilinForm_apply, Module.Basis.map_apply,
    ContinuousLinearEquiv.coe_toLinearEquiv, ← g.restrictOpenTangentSpace_apply U x]
  exact (g.restrictOpenTangentSpace U x).toBilinForm.apply_dualBasis_left
    ((g.restrictOpenTangentSpace U).nondegenerate x) b j k

variable [FiniteDimensional ℝ E]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (U : Opens M)

private lemma contMDiff_mpullback_subtype_val
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (U : Opens M)
    {V : Π y : M, TangentSpace I y} (hV : CMDiff ∞ (T% V)) :
    CMDiff ∞ (T% (VectorField.mpullback I I (Subtype.val : U → M) V)) :=
  hV.mpullback_vectorField (g.isLocalIsometry_subtype_val U).contMDiff
    (g.isLocalIsometry_subtype_val U).isInvertible_mfderiv (by simp)

private lemma curvatureOperator_restrictOpenTangentSpace
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (U : Opens M)
    {X Y Z : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hZ : CMDiff ∞ (T% Z)) (x : U) :
    tangentSpaceOpenEquiv (I := I) x ((g.restrictOpenTangentSpace U).leviCivitaConnection
        |>.curvatureOperator (VectorField.mpullback I I Subtype.val X)
          (VectorField.mpullback I I Subtype.val Y) (VectorField.mpullback I I Subtype.val Z) x) =
      g.leviCivitaConnection.curvatureOperator X Y Z x := by
  have hf := g.isLocalIsometry_subtype_val U
  have hlc := (g.restrictOpenTangentSpace U).isLeviCivitaConnection_leviCivitaConnection
  have hlc' := g.isLeviCivitaConnection_leviCivitaConnection
  have hZd : MDiff (T% Z) := hZ.mdifferentiable (by simp)
  have hpull {W : Π y : M, TangentSpace I y} :
      (fun y : U ↦ (g.restrictOpenTangentSpace U).leviCivitaConnection
          (VectorField.mpullback I I Subtype.val Z) y
          (VectorField.mpullback I I Subtype.val W y)) =
        VectorField.mpullback I I Subtype.val (fun y ↦ g.leviCivitaConnection Z y (W y)) :=
    funext fun y ↦ hf.mpullback_apply_mpullback_of_isLeviCivitaConnection hlc hlc' (hZd y)
  have hsmooth {W : Π y : M, TangentSpace I y} (hW : CMDiff ∞ (T% W)) :
      MDiff (T% (fun y ↦ g.leviCivitaConnection Z y (W y))) :=
    (g.leviCivitaConnection.contMDiff_apply hW (by simpa using hZ)).mdifferentiable (by simp)
  have hbracket : mlieBracket I (VectorField.mpullback I I (Subtype.val : U → M) X)
        (VectorField.mpullback I I (Subtype.val : U → M) Y) x =
      VectorField.mpullback I I Subtype.val (mlieBracket I X Y) x := by
    let _ : IsManifold I (minSmoothness ℝ 2) M :=
      IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
    exact (mpullback_mlieBracket (hX.mdifferentiable (by simp) x)
      (hY.mdifferentiable (by simp) x) hf.contMDiff.contMDiffAt (by simp)).symm
  rw [← ContinuousLinearEquiv.coe_coe, ← mfderiv_subtype_val, curvatureOperator_apply,
    curvatureOperator_apply, hpull, hpull, hbracket, map_sub, map_sub,
    hf.mfderiv_apply_mpullback_of_isLeviCivitaConnection hlc hlc' (hsmooth hY x),
    hf.mfderiv_apply_mpullback_of_isLeviCivitaConnection hlc hlc' (hsmooth hX x),
    hf.mfderiv_apply_mpullback_of_isLeviCivitaConnection hlc hlc' (hZd x),
    hf.mfderiv_apply_mpullback, hf.mfderiv_apply_mpullback, hf.mfderiv_apply_mpullback]

variable [T2Space M]

private lemma exists_contMDiff_mpullback_subtype_val
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (U : Opens M)
    {x : U} (u : TangentSpace I x) :
    ∃ X : Π y : M, TangentSpace I y, CMDiff ∞ (T% X) ∧
      VectorField.mpullback I I (Subtype.val : U → M) X x = u ∧
      X x = tangentSpaceOpenEquiv (I := I) x u := by
  obtain ⟨X, hX, hXu⟩ := exists_contMDiff_section_eq I E ∞ (tangentSpaceOpenEquiv (I := I) x u)
  have hf := g.isLocalIsometry_subtype_val U
  refine ⟨X, hX, (hf.isInvertible_mfderiv x).injective ?_, hXu⟩
  rw [hf.mfderiv_apply_mpullback, hXu, mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe]

/-- Restriction of the lowered `(0, 4)` Riemann tensor to an open submanifold `U`. -/
theorem riemannTensor_restrictOpenTangentSpace (x : U) (u v w z : TangentSpace I x) :
    (g.restrictOpenTangentSpace U).riemannTensor
        (g.restrictOpenTangentSpace U).leviCivitaConnection x u v w z =
      g.riemannTensor g.leviCivitaConnection x
        (tangentSpaceOpenEquiv (I := I) x u) (tangentSpaceOpenEquiv (I := I) x v)
        (tangentSpaceOpenEquiv (I := I) x w) (tangentSpaceOpenEquiv (I := I) x z) := by
  obtain ⟨X, hX, hXu, hXf⟩ := exists_contMDiff_mpullback_subtype_val g U u
  obtain ⟨Y, hY, hYv, hYf⟩ := exists_contMDiff_mpullback_subtype_val g U v
  obtain ⟨Z, hZ, hZw, hZf⟩ := exists_contMDiff_mpullback_subtype_val g U w
  rw [riemannTensor_apply, riemannTensor_apply, restrictOpenTangentSpace_apply,
    ← hXf, ← hYf, ← hZf, ← hXu, ← hYv, ← hZw,
    (g.restrictOpenTangentSpace U).leviCivitaConnection.curvatureTensor_apply
      _ (contMDiff_mpullback_subtype_val g U hX) (contMDiff_mpullback_subtype_val g U hY)
      (contMDiff_mpullback_subtype_val g U hZ),
    curvatureOperator_restrictOpenTangentSpace g U hX hY hZ x,
    ← g.leviCivitaConnection.curvatureTensor_apply _ hX hY hZ]

/-- Restriction of the Levi-Civita Ricci tensor to an open submanifold `U`. -/
theorem ricciTensor_restrictOpenTangentSpace (x : U) (u v : TangentSpace I x) :
    (g.restrictOpenTangentSpace U).leviCivitaConnection.ricciTensor x u v =
      g.leviCivitaConnection.ricciTensor x
        (tangentSpaceOpenEquiv (I := I) x u) (tangentSpaceOpenEquiv (I := I) x v) := by
  let τ := tangentSpaceOpenEquiv (I := I) x
  let b := Module.finBasis ℝ (TangentSpace I x)
  rw [(g.restrictOpenTangentSpace U).ricciTensor_eq_sum_riemannTensor_dualBasis _ x b u v,
    g.ricciTensor_eq_sum_riemannTensor_dualBasis _ (x : M) (b.map τ.toLinearEquiv)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [riemannTensor_restrictOpenTangentSpace, dualBasis_restrictOpenTangentSpace g U x b i,
    Module.Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv, τ]

/-- Restriction of scalar curvature to an open submanifold `U`. -/
@[simp] theorem scalarCurvature_restrictOpenTangentSpace (x : U) :
    (g.restrictOpenTangentSpace U).scalarCurvature
        (g.restrictOpenTangentSpace U).leviCivitaConnection x =
      g.scalarCurvature g.leviCivitaConnection x := by
  let τ := tangentSpaceOpenEquiv (I := I) x
  let b := Module.finBasis ℝ (TangentSpace I x)
  rw [(g.restrictOpenTangentSpace U).scalarCurvature_def, g.scalarCurvature_def,
    LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _
      ((g.restrictOpenTangentSpace U).nondegenerate x) _ b,
    LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (g.nondegenerate (x : M)) _
      (b.map τ.toLinearEquiv)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [ricciTensor_restrictOpenTangentSpace, dualBasis_restrictOpenTangentSpace g U x b i,
    Module.Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv, τ]

/-- Restriction of the Schouten tensor to an open submanifold `U`. -/
theorem schoutenTensor_restrictOpenTangentSpace (x : U) (u v : TangentSpace I x) :
    (g.restrictOpenTangentSpace U).schoutenTensor
        (g.restrictOpenTangentSpace U).leviCivitaConnection x u v =
      g.schoutenTensor g.leviCivitaConnection x
        (tangentSpaceOpenEquiv (I := I) x u) (tangentSpaceOpenEquiv (I := I) x v) := by
  simp only [schoutenTensor_apply, TauCeti.finrank_tangentSpace,
    ricciTensor_restrictOpenTangentSpace, scalarCurvature_restrictOpenTangentSpace,
    restrictOpenTangentSpace_apply]

/-- Restriction of the `(0, 4)` Weyl tensor to an open submanifold `U`. -/
theorem weylTensor_restrictOpenTangentSpace (x : U) (u v w z : TangentSpace I x) :
    (g.restrictOpenTangentSpace U).weylTensor
        (g.restrictOpenTangentSpace U).leviCivitaConnection x u v w z =
      g.weylTensor g.leviCivitaConnection x
        (tangentSpaceOpenEquiv (I := I) x u) (tangentSpaceOpenEquiv (I := I) x v)
        (tangentSpaceOpenEquiv (I := I) x w) (tangentSpaceOpenEquiv (I := I) x z) := by
  simp only [weylTensor_apply, kulkarniNomizu_apply, ContinuousLinearMap.toBilinForm_apply,
    riemannTensor_restrictOpenTangentSpace, schoutenTensor_restrictOpenTangentSpace,
    restrictOpenTangentSpace_apply]

/-- Restriction of the quadratic Weyl scalar to an open submanifold `U`. -/
@[simp] theorem weylScalar_restrictOpenTangentSpace (x : U) :
    (g.restrictOpenTangentSpace U).weylScalar x = g.weylScalar x := by
  let τ := tangentSpaceOpenEquiv (I := I) x
  let b := Module.finBasis ℝ (TangentSpace I x)
  rw [(g.restrictOpenTangentSpace U).weylScalar_eq_sum_dualBasis x b,
    g.weylScalar_eq_sum_dualBasis (x : M) (b.map τ.toLinearEquiv)]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [weylTensor_restrictOpenTangentSpace, dualBasis_restrictOpenTangentSpace g U x b,
    Module.Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv, τ]

/-- Restriction of `derivSchoutenTensor` to an open submanifold `U`. -/
@[simp] theorem derivSchoutenTensor_restrictOpenTangentSpace (x : U) (u v w : TangentSpace I x) :
    (g.restrictOpenTangentSpace U).derivSchoutenTensor
        (g.restrictOpenTangentSpace U).leviCivitaConnection x u v w =
      g.derivSchoutenTensor g.leviCivitaConnection x
        (tangentSpaceOpenEquiv (I := I) x u) (tangentSpaceOpenEquiv (I := I) x v)
        (tangentSpaceOpenEquiv (I := I) x w) := by
  have hf := g.isLocalIsometry_subtype_val U
  have hlc := (g.restrictOpenTangentSpace U).isLeviCivitaConnection_leviCivitaConnection
  have hlc' := g.isLeviCivitaConnection_leviCivitaConnection
  obtain ⟨X, hX, hXu, hXf⟩ := exists_contMDiff_mpullback_subtype_val g U u
  obtain ⟨Y, hY, hYv, hYf⟩ := exists_contMDiff_mpullback_subtype_val g U v
  let X' := VectorField.mpullback I I (Subtype.val : U → M) X
  let Y' := VectorField.mpullback I I (Subtype.val : U → M) Y
  have hX' := (contMDiff_mpullback_subtype_val g U hX x).mdifferentiableAt (by simp)
  have hY' := (contMDiff_mpullback_subtype_val g U hY x).mdifferentiableAt (by simp)
  have hXf' := (hX x).mdifferentiableAt (by simp)
  have hYf' := (hY x).mdifferentiableAt (by simp)
  have hfun : (fun y : U ↦ (g.restrictOpenTangentSpace U).schoutenTensor
        (g.restrictOpenTangentSpace U).leviCivitaConnection y (X' y) (Y' y)) =
      (fun z : M ↦ g.schoutenTensor g.leviCivitaConnection z (X z) (Y z)) ∘ Subtype.val :=
    funext fun y ↦ by
      simp only [Function.comp_apply, schoutenTensor_restrictOpenTangentSpace, X', Y',
        ← ContinuousLinearEquiv.coe_coe, ← mfderiv_subtype_val, hf.mfderiv_apply_mpullback]
  have hd_comp := congr($(mvfderiv_comp x
    (g.mdifferentiableAt_schoutenTensor_apply g.leviCivitaConnection hXf' hYf')
    (hf.contMDiff.mdifferentiableAt (by simp))) w)
  simp only [← hfun, ContinuousLinearMap.comp_apply, mfderiv_subtype_val,
    ContinuousLinearEquiv.coe_coe] at hd_comp
  rw [← hXf, ← hYf, ← hXu, ← hYv,
    (g.restrictOpenTangentSpace U).derivSchoutenTensor_apply _ hX' hY' w,
    g.derivSchoutenTensor_apply _ hXf' hYf', hd_comp]
  simp only [schoutenTensor_restrictOpenTangentSpace]
  have hcX := hf.mfderiv_apply_mpullback_of_isLeviCivitaConnection hlc hlc' hXf' w
  have hcY := hf.mfderiv_apply_mpullback_of_isLeviCivitaConnection hlc hlc' hYf' w
  simp only [mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe] at hcX hcY
  rw [hcX, hcY, hXu, hYv, hXf, hYf]

/-- Restriction of the Cotton tensor to an open submanifold `U`. -/
theorem cottonTensor_restrictOpenTangentSpace (x : U) (u v w : TangentSpace I x) :
    (g.restrictOpenTangentSpace U).cottonTensor
        (g.restrictOpenTangentSpace U).leviCivitaConnection x u v w =
      g.cottonTensor g.leviCivitaConnection x
        (tangentSpaceOpenEquiv (I := I) x u) (tangentSpaceOpenEquiv (I := I) x v)
        (tangentSpaceOpenEquiv (I := I) x w) := by
  simp only [cottonTensor_apply, derivSchoutenTensor_restrictOpenTangentSpace]

/-- Restricting an Einstein metric to any open submanifold `U` yields an Einstein metric on `U`. -/
theorem IsEinstein.restrictOpenTangentSpace
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (hg : g.IsEinstein) (U : Opens M) :
    (g.restrictOpenTangentSpace U).IsEinstein := by
  obtain ⟨c, hc⟩ := g.isEinstein_iff.mp hg
  refine g.restrictOpenTangentSpace U |>.isEinstein_iff.mpr
    ⟨c, ((g.restrictOpenTangentSpace U).isEinsteinWith_iff _ c).mpr fun x ↦ ?_⟩
  ext u v
  simp only [ricciTensor_restrictOpenTangentSpace, (g.isEinsteinWith_iff _ c).mp hc (x : M),
    LinearMap.smul_apply, ContinuousLinearMap.toBilinForm_apply, restrictOpenTangentSpace_apply]

private lemma hom_trivial_restrictOpen
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (U : Opens M)
    {α : (z : M) → TangentSpace I z →L[ℝ] ℝ} {x : U}
    (hα : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun z ↦ TotalSpace.mk' (E →L[ℝ] ℝ) z (α z)) (x : M)) (u w : TangentSpace I x) :
    (g.restrictOpenTangentSpace U).leviCivitaConnection.hom (CovariantDerivative.trivial ℝ)
        (fun y : U ↦ (α (y : M)).comp
          (tangentSpaceOpenEquiv (I := I) y).toContinuousLinearMap) x u w =
      g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) α (x : M)
        (tangentSpaceOpenEquiv (I := I) x u) (tangentSpaceOpenEquiv (I := I) x w) := by
  have hf := g.isLocalIsometry_subtype_val U
  have hlc := (g.restrictOpenTangentSpace U).isLeviCivitaConnection_leviCivitaConnection
  have hlc' := g.isLeviCivitaConnection_leviCivitaConnection
  obtain ⟨W, hW, hWw, hWf⟩ := exists_contMDiff_mpullback_subtype_val g U w
  let W' := VectorField.mpullback I I (Subtype.val : U → M) W
  have hW'x := (contMDiff_mpullback_subtype_val g U hW x).mdifferentiableAt (by simp)
  have hWfx := (hW x).mdifferentiableAt (by simp)
  let α' : (y : U) → TangentSpace I y →L[ℝ] ℝ :=
    fun y ↦ (α (y : M)).comp (tangentSpaceOpenEquiv (I := I) y).toContinuousLinearMap
  have hα'x := (mdifferentiableAt_restrictOpen_form_iff U α x).mpr hα
  have hfun : (fun y : U ↦ α' y (W' y)) = (fun z : M ↦ α z (W z)) ∘ Subtype.val := funext fun y ↦ by
    simp only [α', W', Function.comp_apply, ContinuousLinearMap.comp_apply,
      ← mfderiv_subtype_val, hf.mfderiv_apply_mpullback]
  have hαW_diff : MDiffAt (fun z ↦ α z (W z)) (x : M) := by
    simpa [mdifferentiableAt_section_iff] using hα.clm_bundle_apply hWfx
  have hd_comp := congr($(mvfderiv_comp x hαW_diff (hf.contMDiff.mdifferentiableAt (by simp))) u)
  simp only [← hfun, ContinuousLinearMap.comp_apply, mfderiv_subtype_val,
    ContinuousLinearEquiv.coe_coe] at hd_comp
  rw [← hWf, ← hWw, (g.restrictOpenTangentSpace U).leviCivitaConnection.hom_apply
      (CovariantDerivative.trivial ℝ) hα'x hW'x u,
    g.leviCivitaConnection.hom_apply (CovariantDerivative.trivial ℝ) hα hWfx,
    CovariantDerivative.trivial_apply, CovariantDerivative.trivial_apply, hd_comp]
  have hcW := hf.mfderiv_apply_mpullback_of_isLeviCivitaConnection hlc hlc' hWfx u
  simp only [mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe] at hcW
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hcW]

end OpenRestriction

/-! ### 3. Gover–Nurowski $1$-Form $\Lambda$ and Conformal Einstein Tensor $E$ -/

section GoverNurowski

private lemma sum_dualBasis_smulRight_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (B : LinearMap.BilinForm ℝ V) (hnd : B.Nondegenerate)
    (f₁ f₂ : Module.Dual ℝ V) (b₁ : Module.Basis ι₁ ℝ V) (b₂ : Module.Basis ι₂ ℝ V) :
    ∑ i, f₁ (B.dualBasis hnd b₁ i) * f₂ (b₁ i) = ∑ j, f₁ (B.dualBasis hnd b₂ j) * f₂ (b₂ j) := by
  let _ : FiniteDimensional ℝ V := Module.Finite.of_basis b₁
  have h1 := LinearMap.BilinForm.metricTrace_eq_sum_dualBasis B hnd (f₁.smulRight f₂) b₁
  have h2 := LinearMap.BilinForm.metricTrace_eq_sum_dualBasis B hnd (f₁.smulRight f₂) b₂
  simpa only [LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul] using h1.symm.trans h2

private lemma dualBasis_smul_metric_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ι : Type*} [Finite ι] [DecidableEq ι]
    (B : LinearMap.BilinForm ℝ V) (hnd : B.Nondegenerate) {c : ℝ} (hc : c ≠ 0)
    (hnd' : (c • B).Nondegenerate) (b : Module.Basis ι ℝ V) (i : ι) :
    (c • B).dualBasis hnd' b i = c⁻¹ • B.dualBasis hnd b i := by
  let _ := Fintype.ofFinite ι
  refine congrFun ((LinearMap.BilinForm.dualBasis_eq_iff hnd' b
    (fun j ↦ c⁻¹ • B.dualBasis hnd b j)).2 fun j k ↦ ?_) i
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, LinearMap.smul_apply,
    B.apply_dualBasis_left hnd b j k, smul_smul, mul_inv_cancel₀ hc, one_smul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private def localChartCoordCLM (a : M) (i : Fin (Module.finrank ℝ E)) (y : M) :
    TangentSpace I y →L[ℝ] ℝ :=
  (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord i)).comp
    ((trivializationAt E (TangentSpace I) a).continuousLinearMapAt ℝ y)

private lemma localChartCoordCLM_frame (a : M) {y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I) a).baseSet) (i j : Fin (Module.finrank ℝ E)) :
    localChartCoordCLM (I := I) a i y (chartLocalFrame (I := I) a j y) =
      if i = j then 1 else 0 := by
  rw [localChartCoordCLM, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    chartLocalFrame_def, TauCeti.Manifold.continuousLinearMapAt_localFrame (Module.finBasis ℝ E)
      hy j, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

private def localMetricDualFrame (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (a : M)
    (i : Fin (Module.finrank ℝ E)) (y : M) : TangentSpace I y :=
  g.sharp y (localChartCoordCLM (I := I) a i y)

private lemma dualBasis_eq_localMetricDualFrame
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (a : M) {y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I) a).baseSet) :
    ((g y).toBilinForm.dualBasis (g.nondegenerate y)
      ((trivializationAt E (TangentSpace I) a).basisAt (Module.finBasis ℝ E) hy) :
      Fin (Module.finrank ℝ E) → TangentSpace I y) = fun i ↦ g.localMetricDualFrame a i y := by
  have hy' : y ∈ (chartAt H a).source := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hy
  refine (LinearMap.BilinForm.dualBasis_eq_iff (g.nondegenerate y) _ _).2 fun i j ↦ ?_
  rw [ContinuousLinearMap.toBilinForm_apply, ← chartLocalFrame_apply_of_mem_chart_source a hy' j,
    localMetricDualFrame, g.apply_sharp_apply, ContinuousLinearMap.coe_coe,
    localChartCoordCLM_frame a hy i j]
  split_ifs <;> simp_all

private lemma contMDiffOn_localMetricDualFrame
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (a : M) (i : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun y ↦ TotalSpace.mk' E y (g.localMetricDualFrame a i y))
      (trivializationAt E (TangentSpace I) a).baseSet := by
  let e := trivializationAt E (TangentSpace I) a
  let e' := trivializationAt ℝ (Bundle.Trivial M ℝ) a
  have hbase : MapsTo (id : M → M) e.baseSet (e.baseSet ∩ e'.baseSet) := fun _ hy ↦
    ⟨hy, by simp [e', Bundle.Trivial.eq_trivialization]⟩
  exact g.contMDiffOn_sharp le_rfl <|
    TauCeti.Manifold.contMDiffOn_hom_of_localFrame (I := I) (e := e) (e' := e')
      (Module.finBasis ℝ E) contMDiffOn_id hbase fun j y hy ↦
      contMDiffWithinAt_totalSpace_iff.2 ⟨contMDiffWithinAt_id,
        (contMDiffWithinAt_const (c := if i = j then (1 : ℝ) else 0)).congr
          (fun z hz ↦ by simp [Bundle.Trivial.eq_trivialization, e, ← chartLocalFrame_def,
            localChartCoordCLM_frame a hz i j])
          (by simp [Bundle.Trivial.eq_trivialization, e, ← chartLocalFrame_def,
            localChartCoordCLM_frame a hy i j])⟩

private lemma hom_congr_of_eventuallyEq
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    {α₁ α₂ : (x : M) → TangentSpace I x →L[ℝ] ℝ} {x : M}
    (h : ∀ᶠ y in 𝓝 x, α₁ y = α₂ y) :
    cov.hom (CovariantDerivative.trivial ℝ) α₁ x =
      cov.hom (CovariantDerivative.trivial ℝ) α₂ x := by
  let s₁ : M → TotalSpace (E →L[ℝ] ℝ) (fun z ↦ TangentSpace I z →L[ℝ] ℝ) :=
    fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y (α₁ y)
  let s₂ : M → TotalSpace (E →L[ℝ] ℝ) (fun z ↦ TangentSpace I z →L[ℝ] ℝ) :=
    fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y (α₂ y)
  have hmk : s₁ =ᶠ[𝓝 x] s₂ := h.mono fun y hy ↦ by dsimp only [s₁, s₂]; rw [hy]
  by_cases hd₁ : MDiffAt s₁ x
  · have hd₂ : MDiffAt s₂ x := hd₁.congr_of_eventuallyEq hmk.symm
    ext v u
    rw [cov.hom_apply_eq_extend (CovariantDerivative.trivial ℝ) hd₁ v u,
      cov.hom_apply_eq_extend (CovariantDerivative.trivial ℝ) hd₂ v u, h.self_of_nhds]
    have hext : (fun y ↦ α₁ y (extend E u y)) =ᶠ[𝓝 x] fun y ↦ α₂ y (extend E u y) :=
      h.mono fun y hy ↦ by dsimp only; rw [hy]
    rw [CovariantDerivative.trivial_apply, CovariantDerivative.trivial_apply, hext.mvfderiv_eq]
  · have hd₂ : ¬ MDiffAt s₂ x := fun h₂ ↦ hd₁ (h₂.congr_of_eventuallyEq hmk)
    rw [cov.hom_eq_zero_of_not_mdifferentiableAt (CovariantDerivative.trivial ℝ) hd₁,
      cov.hom_eq_zero_of_not_mdifferentiableAt (CovariantDerivative.trivial ℝ) hd₂]

variable [T2Space M]

/-- The **Gover–Nurowski 1-form** `Λ_g` at `x ∈ M`:
`Λ_g(u) = (-4 / g.weylScalar x) ∑_{a, m, p} W_g(u, d_a, d_m, d_p) Cot_g(b_a, b_p, b_m)`. -/
def goverNurowskiForm (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    TangentSpace I x →L[ℝ] ℝ :=
  let _ := VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  let b := Module.finBasis ℝ (TangentSpace I x)
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  LinearMap.toContinuousLinearMap
    ((-4 / g.weylScalar x) • ∑ a, ∑ m, ∑ p,
      g.cottonTensor g.leviCivitaConnection x (b a) (b p) (b m) •
        (((g.weylTensor g.leviCivitaConnection x).flip (d a)).flip (d m)).flip (d p))

theorem goverNurowskiForm_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    g.goverNurowskiForm x =
      let _ := VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
      let b := Module.finBasis ℝ (TangentSpace I x)
      let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
      LinearMap.toContinuousLinearMap
        ((-4 / g.weylScalar x) • ∑ a, ∑ m, ∑ p,
          g.cottonTensor g.leviCivitaConnection x (b a) (b p) (b m) •
            (((g.weylTensor g.leviCivitaConnection x).flip (d a)).flip (d m)).flip (d p)) := by rfl

@[simp, grind =]
theorem goverNurowskiForm_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (u : TangentSpace I x) :
    g.goverNurowskiForm x u =
      let b := Module.finBasis ℝ (TangentSpace I x)
      let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
      (-4 / g.weylScalar x) * ∑ a, ∑ m, ∑ p,
        g.weylTensor g.leviCivitaConnection x u (d a) (d m) (d p) *
          g.cottonTensor g.leviCivitaConnection x (b a) (b p) (b m) := by
  rw [goverNurowskiForm_def]
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.flip_apply, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun m _ ↦
    Finset.sum_congr rfl fun p _ ↦ mul_comm _ _

/-- Basis-independent dual-basis expansion of `goverNurowskiForm` in any finite basis `b`. -/
theorem goverNurowskiForm_eq_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (u : TangentSpace I x) :
    g.goverNurowskiForm x u =
      (-4 / g.weylScalar x) * ∑ a, ∑ m, ∑ p,
        g.weylTensor g.leviCivitaConnection x u
            ((g x).toBilinForm.dualBasis (g.nondegenerate x) b a)
            ((g x).toBilinForm.dualBasis (g.nondegenerate x) b m)
            ((g x).toBilinForm.dualBasis (g.nondegenerate x) b p) *
          g.cottonTensor g.leviCivitaConnection x (b a) (b p) (b m) := by
  let b₀ := Module.finBasis ℝ (TangentSpace I x)
  let d₀ := (g x).toBilinForm.dualBasis (g.nondegenerate x) b₀
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  let W := g.weylTensor g.leviCivitaConnection x
  let C := g.cottonTensor g.leviCivitaConnection x
  rw [g.goverNurowskiForm_apply x u]; dsimp only; congr 1
  have hstep3 (x₁ y₁ x₂ y₂ : TangentSpace I x) :
      ∑ p, W u x₁ x₂ (d₀ p) * C y₁ (b₀ p) y₂ = ∑ p, W u x₁ x₂ (d p) * C y₁ (b p) y₂ :=
    sum_dualBasis_smulRight_eq (g x).toBilinForm (g.nondegenerate x)
      (W u x₁ x₂) ((C y₁).flip y₂) b₀ b
  have hstep2 (x₁ y₁ x₃ y₃ : TangentSpace I x) :
      ∑ m, W u x₁ (d₀ m) x₃ * C y₁ y₃ (b₀ m) = ∑ m, W u x₁ (d m) x₃ * C y₁ y₃ (b m) :=
    sum_dualBasis_smulRight_eq (g x).toBilinForm (g.nondegenerate x)
      ((W u x₁).flip x₃) (C y₁ y₃) b₀ b
  have hstep1 (x₂ y₂ x₃ y₃ : TangentSpace I x) :
      ∑ a, W u (d₀ a) x₂ x₃ * C (b₀ a) y₃ y₂ = ∑ a, W u (d a) x₂ x₃ * C (b a) y₃ y₂ :=
    sum_dualBasis_smulRight_eq (g x).toBilinForm (g.nondegenerate x)
      (((W u).flip x₂).flip x₃) ((C.flip y₃).flip y₂) b₀ b
  have h23 (a) : ∑ m, ∑ p, W u (d₀ a) (d₀ m) (d₀ p) * C (b₀ a) (b₀ p) (b₀ m) =
      ∑ p, ∑ m, W u (d₀ a) (d m) (d p) * C (b₀ a) (b p) (b m) :=
    (Finset.sum_congr rfl fun m _ ↦ hstep3 _ _ _ _).trans
      (Finset.sum_comm.trans (Finset.sum_congr rfl fun p _ ↦ hstep2 _ _ _ _))
  refine (Finset.sum_congr rfl fun a _ ↦ h23 a).trans (Finset.sum_comm.trans ?_)
  refine (Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm.trans
    (Finset.sum_congr rfl fun m _ ↦ hstep1 _ _ _ _)).trans ?_
  exact Finset.sum_comm.trans ((Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans
    Finset.sum_comm)

/-- The contravariant **Gover–Nurowski vector** `Λ_g^♯ := g.sharp x (g.goverNurowskiForm x)`. -/
def goverNurowskiVec (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    TangentSpace I x := g.sharp x (g.goverNurowskiForm x)

theorem goverNurowskiVec_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    g.goverNurowskiVec x = g.sharp x (g.goverNurowskiForm x) := by rfl

@[simp, grind =] theorem apply_goverNurowskiVec
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) (u : TangentSpace I x) :
    g x (g.goverNurowskiVec x) u = g.goverNurowskiForm x u :=
  g.apply_sharp_apply x (g.goverNurowskiForm x) u

/-- Whenever `g.cottonTensor g.leviCivitaConnection x = 0`, `g.goverNurowskiForm x = 0`. -/
theorem goverNurowskiForm_eq_zero_of_cottonTensor_eq_zero
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {x : M}
    (hcot : g.cottonTensor g.leviCivitaConnection x = 0) :
    g.goverNurowskiForm x = 0 := by ext u; simp [goverNurowskiForm_apply, hcot]

/-- Every Einstein pseudo-Riemannian metric has identically vanishing Gover–Nurowski 1-form. -/
theorem IsEinstein.goverNurowskiForm_eq_zero
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (hE : g.IsEinstein) (x : M) :
    g.goverNurowskiForm x = 0 :=
  g.goverNurowskiForm_eq_zero_of_cottonTensor_eq_zero (hE.cottonTensor_eq_zero x)

/-- Restriction of `goverNurowskiForm` to an open submanifold `U`. -/
theorem goverNurowskiForm_restrictOpenTangentSpace
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (U : Opens M)
    (x : U) (u : TangentSpace I x) :
    (g.restrictOpenTangentSpace U).goverNurowskiForm x u =
      g.goverNurowskiForm x (tangentSpaceOpenEquiv (I := I) x u) := by
  let τ := tangentSpaceOpenEquiv (I := I) x
  let b := Module.finBasis ℝ (TangentSpace I x)
  rw [(g.restrictOpenTangentSpace U).goverNurowskiForm_eq_sum_dualBasis x b u,
    g.goverNurowskiForm_eq_sum_dualBasis (x : M) (b.map τ.toLinearEquiv) (τ u),
    weylScalar_restrictOpenTangentSpace]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun m _ ↦
    Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [dualBasis_restrictOpenTangentSpace g U x b, Module.Basis.map_apply,
    ContinuousLinearEquiv.coe_toLinearEquiv, weylTensor_restrictOpenTangentSpace,
    cottonTensor_restrictOpenTangentSpace, τ]

/-- Pointwise `C^∞` regularity of `g.goverNurowskiForm` where `g.weylScalar x ≠ 0`. -/
theorem contMDiffAt_goverNurowskiForm (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {x : M} (hgW : g.weylScalar x ≠ 0) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y (g.goverNurowskiForm y)) x := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let e := trivializationAt E (TangentSpace I) x
  let e' := trivializationAt ℝ (Bundle.Trivial M ℝ) x
  have hW_open : IsOpen (e.baseSet ∩ {y : M | g.weylScalar y ≠ 0}) :=
    e.open_baseSet.inter (isOpen_ne_fun g.continuous_weylScalar continuous_const)
  have hnhds := hW_open.mem_nhds ⟨mem_baseSet_trivializationAt E (TangentSpace I) x, hgW⟩
  have hbase : MapsTo (id : M → M) (e.baseSet ∩ {y : M | g.weylScalar y ≠ 0})
      (e.baseSet ∩ e'.baseSet) := fun _ hy ↦
    ⟨hy.1, by simp [e', Bundle.Trivial.eq_trivialization]⟩
  let F := chartLocalFrame (I := I) x
  let D := g.localMetricDualFrame x
  refine (TauCeti.Manifold.contMDiffOn_hom_of_localFrame (I := I) (e := e) (e' := e')
    (Module.finBasis ℝ E) contMDiffOn_id hbase fun j z hz ↦ ?_).contMDiffAt hnhds
  have hFz (m) : CMDiffAt ∞ (T% (F m)) z :=
    (contMDiffOn_chartLocalFrame (I := I) (n := ∞) x m).contMDiffAt (e.open_baseSet.mem_nhds hz.1)
  have hDz (m) : CMDiffAt ∞ (T% (D m)) z :=
    (g.contMDiffOn_localMetricDualFrame x m).contMDiffAt (e.open_baseSet.mem_nhds hz.1)
  have hval : ContMDiffAt I 𝓘(ℝ) ∞
      (fun y ↦ (-4 * (g.weylScalar y)⁻¹) * ∑ a, ∑ m, ∑ p,
        g.weylTensor g.leviCivitaConnection y (F j y) (D a y) (D m y) (D p y) *
          g.cottonTensor g.leviCivitaConnection y (F a y) (F p y) (F m y)) z :=
    (contMDiffAt_const.mul ((g.contMDiff_weylScalar z).inv₀ hz.2)).mul <|
      contMDiffAt_finsetSum fun a _ ↦ contMDiffAt_finsetSum fun m _ ↦
        contMDiffAt_finsetSum fun p _ ↦
          (g.contMDiffAt_weylTensor_apply g.leviCivitaConnection (hFz j)
            (hDz a) (hDz m) (hDz p)).mul
            (g.contMDiffAt_cottonTensor_apply g.leviCivitaConnection (hFz a) (hFz p) (hFz m))
  have heq : ∀ y ∈ e.baseSet ∩ {y : M | g.weylScalar y ≠ 0},
      g.goverNurowskiForm y (F j y) =
        (-4 * (g.weylScalar y)⁻¹) * ∑ a, ∑ m, ∑ p,
          g.weylTensor g.leviCivitaConnection y (F j y) (D a y) (D m y) (D p y) *
            g.cottonTensor g.leviCivitaConnection y (F a y) (F p y) (F m y) := by
    intro y hy
    have hy' : y ∈ (chartAt H x).source := by
      simpa only [e, TangentBundle.trivializationAt_baseSet] using hy.1
    rw [g.goverNurowskiForm_eq_sum_dualBasis y (e.basisAt (Module.finBasis ℝ E) hy.1),
      div_eq_mul_inv]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun m _ ↦
      Finset.sum_congr rfl fun p _ ↦ ?_
    have hd := g.dualBasis_eq_localMetricDualFrame x hy.1
    dsimp only [F, D]
    rw [congrFun hd a, congrFun hd m, congrFun hd p,
      ← chartLocalFrame_apply_of_mem_chart_source x hy' a,
      ← chartLocalFrame_apply_of_mem_chart_source x hy' p,
      ← chartLocalFrame_apply_of_mem_chart_source x hy' m]
  refine contMDiffWithinAt_totalSpace_iff.2 ⟨contMDiffWithinAt_id,
    hval.contMDiffWithinAt.congr (fun y hy ↦ ?_) ?_⟩
  · simp only [Bundle.Trivial.eq_trivialization, Bundle.Trivial.trivialization_apply, id_eq]
    exact (heq y hy).symm ▸
      congrArg (g.goverNurowskiForm y) (congrFun (congrFun (chartLocalFrame_def x) j) y).symm
  · simp only [Bundle.Trivial.eq_trivialization, Bundle.Trivial.trivialization_apply, id_eq]
    exact (heq z hz).symm ▸
      congrArg (g.goverNurowskiForm z) (congrFun (congrFun (chartLocalFrame_def x) j) z).symm

/-- When `g.weylScalar` is nowhere-vanishing, `g.goverNurowskiForm` is smooth (`C^∞`). -/
theorem contMDiff_goverNurowskiForm (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hgW : ∀ x, g.weylScalar x ≠ 0) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (g.goverNurowskiForm x)) :=
  fun x ↦ g.contMDiffAt_goverNurowskiForm (hgW x)

/-- When `g.weylScalar` is nowhere-vanishing, `g.goverNurowskiVec` is smooth (`C^∞`). -/
theorem contMDiff_goverNurowskiVec (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hgW : ∀ x, g.weylScalar x ≠ 0) : CMDiff ∞ (T% g.goverNurowskiVec) :=
  g.contMDiff_sharp le_rfl (g.contMDiff_goverNurowskiForm hgW)

/-- **Four-dimensional conformal transformation law of `goverNurowskiForm`**: if `dim E = 4`,
`g = g₀.conformalScaleNeZero Θ hΘ hΘ_ne`, and `g₀.weylScalar x ≠ 0`, then
`g₀.goverNurowskiForm x = g.goverNurowskiForm x - logDerivForm Θ x`. -/
theorem goverNurowskiForm_conformalScaleNeZero
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hdim : Module.finrank ℝ E = 4) (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ)
    (hΘ_ne : ∀ x, Θ x ≠ 0) {x : M} (hW : g₀.weylScalar x ≠ 0) :
    g₀.goverNurowskiForm x =
      (g₀.conformalScaleNeZero Θ hΘ hΘ_ne).goverNurowskiForm x - logDerivForm (I := I) Θ x := by
  let g := g₀.conformalScaleNeZero Θ hΘ hΘ_ne
  let Υ := logDerivForm (I := I) Θ
  have hn2 : Module.finrank ℝ E ≠ 2 := by omega
  have hn3 : 3 ≤ Module.finrank ℝ E := by omega
  have hΘx : Θ x ≠ 0 := hΘ_ne x
  have hΘ2 : Θ x ^ 2 ≠ 0 := pow_ne_zero 2 hΘx
  have hWs := g₀.weylScalar_conformalScaleNeZero Θ hΘ hΘ_ne hn2 x
  have hgW : g.weylScalar x ≠ 0 := fun h0 ↦ hW (by rw [hWs, h0, mul_zero])
  ext u
  rw [_root_.sub_apply]
  let b := Module.finBasis ℝ (TangentSpace I x)
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  let d₀ := (g₀ x).toBilinForm.dualBasis (g₀.nondegenerate x) b
  have hmetric : (g x).toBilinForm = (Θ x ^ 2) • (g₀ x).toBilinForm := by
    ext p q; exact g₀.conformalScaleNeZero_apply Θ hΘ hΘ_ne x p q
  have hd_rel (i) : d₀ i = (Θ x ^ 2) • d i := by
    have hd' : d i = (Θ x ^ 2)⁻¹ • d₀ i := by
      dsimp only [d, d₀]
      have hnd' : ((Θ x ^ 2) • (g₀ x).toBilinForm).Nondegenerate := hmetric ▸ g.nondegenerate x
      simpa only [hmetric] using
        dualBasis_smul_metric_apply (g₀ x).toBilinForm (g₀.nondegenerate x) hΘ2 hnd' b i
    rw [hd', smul_smul, mul_inv_cancel₀ hΘ2, one_smul]
  have hW_scale (a m p) :
      g₀.weylTensor g₀.leviCivitaConnection x u (d₀ a) (d₀ m) (d₀ p) =
        Θ x ^ 4 * g.weylTensor g.leviCivitaConnection x u (d a) (d m) (d p) := by
    have hw := g₀.weylTensor_conformalScaleNeZero_apply Θ hΘ hΘ_ne hn2 x u (d a) (d m) (d p)
    simp only [hd_rel, map_smul, LinearMap.smul_apply, smul_eq_mul]
    dsimp only [g] at hw ⊢; linear_combination -Θ x ^ 4 * hw
  change g₀.goverNurowskiForm x u = g.goverNurowskiForm x u - Υ x u
  rw [g₀.goverNurowskiForm_eq_sum_dualBasis x b u, g.goverNurowskiForm_eq_sum_dualBasis x b u]
  dsimp only [d, d₀] at *; rw [hWs]
  have hsum :
      ∑ a, ∑ m, ∑ p,
          g₀.weylTensor g₀.leviCivitaConnection x u
              ((g₀ x).toBilinForm.dualBasis (g₀.nondegenerate x) b a)
              ((g₀ x).toBilinForm.dualBasis (g₀.nondegenerate x) b m)
              ((g₀ x).toBilinForm.dualBasis (g₀.nondegenerate x) b p) *
            g₀.cottonTensor g₀.leviCivitaConnection x (b a) (b p) (b m) =
        Θ x ^ 4 * (∑ a, ∑ m, ∑ p,
            g.weylTensor g.leviCivitaConnection x u
                ((g x).toBilinForm.dualBasis (g.nondegenerate x) b a)
                ((g x).toBilinForm.dualBasis (g.nondegenerate x) b m)
                ((g x).toBilinForm.dualBasis (g.nondegenerate x) b p) *
              g.cottonTensor g.leviCivitaConnection x (b a) (b p) (b m) +
          g.weylQuadContractBilin x u (g.sharp x (Υ x))) := by
    rw [g.weylQuadContractBilin_eq_sum_dualBasis x b u (g.sharp x (Υ x)),
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hcot := g₀.cottonTensor_conformalScaleNeZero Θ hΘ hΘ_ne hn3 x (b a) (b p) (b m)
    have hanti := g.weylTensor_antisymm_first g.leviCivitaConnection x (b a) (g.sharp x (Υ x))
      (b m) (b p)
    dsimp only [g, Υ] at hcot
    rw [hW_scale, hcot, hanti]; ring
  rw [hsum, g.weylQuadContractBilin_apply_eq_quarter_weylScalar_mul hdim x u (g.sharp x (Υ x)),
    g.apply_comm x u (g.sharp x (Υ x)), g.apply_sharp_apply, ContinuousLinearMap.coe_coe]
  dsimp only [g] at hgW ⊢
  field_simp; ring

/-- Contravariant transformation law of `goverNurowskiVec` in dimension `4`. -/
theorem goverNurowskiVec_conformalScaleNeZero
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hdim : Module.finrank ℝ E = 4) (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ)
    (hΘ_ne : ∀ x, Θ x ≠ 0) {x : M} (hW : g₀.weylScalar x ≠ 0) :
    let g := g₀.conformalScaleNeZero Θ hΘ hΘ_ne
    g₀.goverNurowskiVec x =
      Θ x ^ 2 • (g.goverNurowskiVec x - g.sharp x (logDerivForm (I := I) Θ x)) := by
  intro g
  have hform := g₀.goverNurowskiForm_conformalScaleNeZero hdim Θ hΘ hΘ_ne hW
  have hsub : ((g.goverNurowskiForm x - logDerivForm (I := I) Θ x :
      TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x)) =
      (g.goverNurowskiForm x : Module.Dual ℝ (TangentSpace I x)) -
        (logDerivForm (I := I) Θ x : Module.Dual ℝ (TangentSpace I x)) := rfl
  rw [g₀.goverNurowskiVec_def, g.goverNurowskiVec_def, hform]
  dsimp only [g] at hsub ⊢
  rw [hsub, map_sub, sharp_conformalScaleNeZero, sharp_conformalScaleNeZero, ← smul_sub,
    smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 (hΘ_ne x)), one_smul]

/-- If `g₀` is Einstein in dimension `4` and `g = Θ^2 g₀` has `g.weylScalar x ≠ 0`, then
`g.goverNurowskiForm x = logDerivForm Θ x`. -/
theorem goverNurowskiForm_eq_logDerivForm_of_isEinstein
    {g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)} (hEin : g₀.IsEinstein)
    (hdim : Module.finrank ℝ E = 4) (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ)
    (hΘ_ne : ∀ x, Θ x ≠ 0) {x : M}
    (hW : (g₀.conformalScaleNeZero Θ hΘ hΘ_ne).weylScalar x ≠ 0) :
    (g₀.conformalScaleNeZero Θ hΘ hΘ_ne).goverNurowskiForm x = logDerivForm (I := I) Θ x := by
  have hW₀ : g₀.weylScalar x ≠ 0 := by
    rw [g₀.weylScalar_conformalScaleNeZero Θ hΘ hΘ_ne (by omega) x]
    exact mul_ne_zero (pow_ne_zero 4 (hΘ_ne x)) hW
  have hlaw := g₀.goverNurowskiForm_conformalScaleNeZero hdim Θ hΘ hΘ_ne hW₀
  rw [hEin.goverNurowskiForm_eq_zero x, eq_comm, sub_eq_zero] at hlaw
  exact hlaw

/-- The **Gover–Nurowski pre-bilinear form** `P_g(a, b) + (∇^g_a Λ_g)(b) + Λ_g(a) Λ_g(b)`. -/
def goverNurowskiPreBilin (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  LinearMap.mk₂ ℝ
    (fun a b ↦ g.schoutenTensor g.leviCivitaConnection x a b +
      g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) g.goverNurowskiForm x a b +
      g.goverNurowskiForm x a * g.goverNurowskiForm x b)
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply, _root_.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, _root_.smul_apply,
      smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [map_add]; ring)
    (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul]; ring)

theorem goverNurowskiPreBilin_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    g.goverNurowskiPreBilin x =
      LinearMap.mk₂ ℝ
        (fun a b ↦ g.schoutenTensor g.leviCivitaConnection x a b +
          g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) g.goverNurowskiForm x a b +
          g.goverNurowskiForm x a * g.goverNurowskiForm x b)
        (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply, _root_.add_apply]; ring)
        (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, _root_.smul_apply,
          smul_eq_mul]; ring)
        (fun _ _ _ ↦ by simp only [map_add]; ring)
        (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul]; ring) := by rfl

@[simp, grind =]
theorem goverNurowskiPreBilin_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (a b : TangentSpace I x) :
    g.goverNurowskiPreBilin x a b =
      g.schoutenTensor g.leviCivitaConnection x a b +
        g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) g.goverNurowskiForm x a b +
        g.goverNurowskiForm x a * g.goverNurowskiForm x b := by rfl

/-- The **Gover–Nurowski conformal Einstein tensor** `E_g = tf_g(P_g + ∇ Λ_g + Λ_g ⊗ Λ_g)`. -/
def goverNurowskiTensor (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  (g x).toBilinForm.traceFreePart (g.nondegenerate x) (g.goverNurowskiPreBilin x)

theorem goverNurowskiTensor_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    g.goverNurowskiTensor x =
      (g x).toBilinForm.traceFreePart (g.nondegenerate x) (g.goverNurowskiPreBilin x) := by rfl

@[simp, grind =]
theorem goverNurowskiTensor_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (a b : TangentSpace I x) :
    g.goverNurowskiTensor x a b =
      g.goverNurowskiPreBilin x a b -
        ((g x).toBilinForm.metricTrace (g.nondegenerate x) (g.goverNurowskiPreBilin x) /
          (Module.finrank ℝ (TangentSpace I x) : ℝ)) * g x a b := by
  rw [goverNurowskiTensor_def, LinearMap.BilinForm.traceFreePart_apply]; rfl

private lemma traceFreePart_schoutenTensor
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (hn : 3 ≤ Module.finrank ℝ E) (x : M) :
    (g x).toBilinForm.traceFreePart (g.nondegenerate x) (g.schoutenTensor cov x) =
      ((Module.finrank ℝ E : ℝ) - 2)⁻¹ •
        (g x).toBilinForm.traceFreePart (g.nondegenerate x) (cov.ricciTensor x) := by
  have hn0 : (Module.finrank ℝ (TangentSpace I x) : ℝ) ≠ 0 := by
    rw [TauCeti.finrank_tangentSpace]; exact_mod_cast (show Module.finrank ℝ E ≠ 0 by omega)
  rw [schoutenTensor_def, LinearMap.BilinForm.traceFreePart_smul,
    LinearMap.BilinForm.traceFreePart_sub, LinearMap.BilinForm.traceFreePart_smul,
    LinearMap.BilinForm.traceFreePart_self _ _ hn0, smul_zero, sub_zero,
    TauCeti.finrank_tangentSpace]

/-- Restriction of `goverNurowskiPreBilin` to an open submanifold `U`. -/
theorem goverNurowskiPreBilin_restrictOpenTangentSpace
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (U : Opens M)
    (x : U) (a b : TangentSpace I x) :
    (g.restrictOpenTangentSpace U).goverNurowskiPreBilin x a b =
      g.goverNurowskiPreBilin x (tangentSpaceOpenEquiv (I := I) x a)
        (tangentSpaceOpenEquiv (I := I) x b) := by
  let gU := g.restrictOpenTangentSpace U
  let τ := tangentSpaceOpenEquiv (I := I) x
  have hpull : gU.goverNurowskiForm =
      fun y : U ↦ (g.goverNurowskiForm (y : M)).comp
        (tangentSpaceOpenEquiv (I := I) y).toContinuousLinearMap := by
    funext y; ext v; exact goverNurowskiForm_restrictOpenTangentSpace g U y v
  have hhom : gU.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ)
        gU.goverNurowskiForm x a b =
      g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ)
        g.goverNurowskiForm (x : M) (τ a) (τ b) := by
    by_cases hα : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
        (fun z : M ↦ TotalSpace.mk' (E →L[ℝ] ℝ) z (g.goverNurowskiForm z)) (x : M)
    · rw [hpull]; exact hom_trivial_restrictOpen g U hα a b
    · have hαU : ¬ MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
          (fun y : U ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y (gU.goverNurowskiForm y)) x := by
        rw [hpull]
        exact (mdifferentiableAt_restrictOpen_form_iff U g.goverNurowskiForm x).not.mpr hα
      rw [gU.leviCivitaConnection.hom_eq_zero_of_not_mdifferentiableAt
          (CovariantDerivative.trivial ℝ) hαU,
        g.leviCivitaConnection.hom_eq_zero_of_not_mdifferentiableAt
          (CovariantDerivative.trivial ℝ) hα]
      simp
  simp only [goverNurowskiPreBilin_apply, schoutenTensor_restrictOpenTangentSpace,
    goverNurowskiForm_restrictOpenTangentSpace, hhom, gU, τ]

/-- Restriction of `goverNurowskiTensor` to an open submanifold `U`. -/
theorem goverNurowskiTensor_restrictOpenTangentSpace
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (U : Opens M)
    (x : U) (a b : TangentSpace I x) :
    (g.restrictOpenTangentSpace U).goverNurowskiTensor x a b =
      g.goverNurowskiTensor x (tangentSpaceOpenEquiv (I := I) x a)
        (tangentSpaceOpenEquiv (I := I) x b) := by
  let gU := g.restrictOpenTangentSpace U
  let τ := tangentSpaceOpenEquiv (I := I) x
  let bl := Module.finBasis ℝ (TangentSpace I x)
  have htr : (gU x).toBilinForm.metricTrace (gU.nondegenerate x) (gU.goverNurowskiPreBilin x) =
      (g (x : M)).toBilinForm.metricTrace (g.nondegenerate (x : M))
        (g.goverNurowskiPreBilin (x : M)) := by
    rw [LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (gU.nondegenerate x) _ bl,
      LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (g.nondegenerate (x : M)) _
        (bl.map τ.toLinearEquiv)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [dualBasis_restrictOpenTangentSpace g U x bl, Module.Basis.map_apply,
      ContinuousLinearEquiv.coe_toLinearEquiv, goverNurowskiPreBilin_restrictOpenTangentSpace,
      gU, τ]
  simp only [goverNurowskiTensor_apply, goverNurowskiPreBilin_restrictOpenTangentSpace,
    restrictOpenTangentSpace_apply, TauCeti.finrank_tangentSpace, htr, gU]

/-- On any Einstein pseudo-Riemannian manifold of dimension `3 ≤ dim E`, `goverNurowskiTensor = 0`.
-/
theorem IsEinstein.goverNurowskiTensor_eq_zero
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (hE : g.IsEinstein)
    (hn : 3 ≤ Module.finrank ℝ E) (x : M) :
    g.goverNurowskiTensor x = 0 := by
  have hform : g.goverNurowskiForm = 0 := funext hE.goverNurowskiForm_eq_zero
  have hhom : g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) g.goverNurowskiForm x =
      0 := by
    rw [hform]
    exact (g.leviCivitaConnection.hom
      (CovariantDerivative.trivial ℝ)).isCovariantDerivativeOnUniv.zero trivial
  have hpre : g.goverNurowskiPreBilin x = g.schoutenTensor g.leviCivitaConnection x := by
    ext a b; simp [goverNurowskiPreBilin_apply, hE.goverNurowskiForm_eq_zero x, hhom]
  obtain ⟨c, hc⟩ := g.isEinstein_iff.mp hE
  have hn0 : (Module.finrank ℝ (TangentSpace I x) : ℝ) ≠ 0 := by
    rw [TauCeti.finrank_tangentSpace]; exact_mod_cast (show Module.finrank ℝ E ≠ 0 by omega)
  rw [goverNurowskiTensor_def, hpre, g.schoutenTensor_eq_of_isEinsteinWith hc hn x,
    LinearMap.BilinForm.traceFreePart_smul, LinearMap.BilinForm.traceFreePart_self _ _ hn0,
    smul_zero]

/-- **Universal four-dimensional conformal invariance of `goverNurowskiTensor`**: if `dim E = 4`,
`Θ` is smooth and nowhere-vanishing, and `g₀.weylScalar x ≠ 0`, then
`g₀.goverNurowskiTensor x = (g₀.conformalScaleNeZero Θ hΘ hΘ_ne).goverNurowskiTensor x`. -/
theorem goverNurowskiTensor_conformalScaleNeZero
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hdim : Module.finrank ℝ E = 4) (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ)
    (hΘ_ne : ∀ x, Θ x ≠ 0) {x : M} (hW : g₀.weylScalar x ≠ 0) :
    g₀.goverNurowskiTensor x =
      (g₀.conformalScaleNeZero Θ hΘ hΘ_ne).goverNurowskiTensor x := by
  let g := g₀.conformalScaleNeZero Θ hΘ hΘ_ne
  let Υ := logDerivForm (I := I) Θ
  have hn2 : Module.finrank ℝ E ≠ 2 := by omega
  have hn3 : 3 ≤ Module.finrank ℝ E := by omega
  have hΘ2 : Θ x ^ 2 ≠ 0 := pow_ne_zero 2 (hΘ_ne x)
  have hWs := g₀.weylScalar_conformalScaleNeZero Θ hΘ hΘ_ne hn2 x
  have hgWx : g.weylScalar x ≠ 0 := fun h0 ↦ hW (by rw [hWs, h0, mul_zero])
  have hW_nhds : ∀ᶠ y in 𝓝 x, g₀.weylScalar y ≠ 0 :=
    (isOpen_ne_fun g₀.continuous_weylScalar continuous_const).mem_nhds hW
  have hΛ_ev : ∀ᶠ y in 𝓝 x, g₀.goverNurowskiForm y = (g.goverNurowskiForm - Υ) y :=
    hW_nhds.mono fun y hy ↦ g₀.goverNurowskiForm_conformalScaleNeZero hdim Θ hΘ hΘ_ne hy
  have hΛx : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y (g.goverNurowskiForm y)) x :=
    (g.contMDiffAt_goverNurowskiForm hgWx).mdifferentiableAt (by simp)
  have hΥx : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y (Υ y)) x :=
    mdifferentiableAt_logDerivForm hΘ hΘ_ne x
  have hdiff := mdifferentiableAt_sub_section hΛx hΥx
  have hhom_eq := hom_congr_of_eventuallyEq (cov := g₀.leviCivitaConnection) hΛ_ev
  have hhom_scale (a b : TangentSpace I x) :
      g₀.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) g₀.goverNurowskiForm x a b =
        g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) g.goverNurowskiForm x a b -
          g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) Υ x a b +
          (g.goverNurowskiForm x - Υ x) (g.conformalTransitionTensor Υ x a b) := by
    rw [hhom_eq, g₀.hom_trivial_of_conformalScaleNeZero Θ hΘ hΘ_ne hdiff a b]
    have hsub := (g.leviCivitaConnection.hom
      (CovariantDerivative.trivial ℝ)).isCovariantDerivativeOnUniv.sub hΛx hΥx
    dsimp only [g] at hsub ⊢
    rw [hsub, _root_.sub_apply, _root_.sub_apply, Pi.sub_apply]
  have hpre : g₀.goverNurowskiPreBilin x =
      g.goverNurowskiPreBilin x +
        ((1 / 2 : ℝ) * g x (g.sharp x (Υ x)) (g.sharp x (Υ x)) -
          g.goverNurowskiForm x (g.sharp x (Υ x))) • (g x).toBilinForm := by
    ext a b
    have hP := g₀.schoutenTensor_conformalScaleNeZero Θ hΘ hΘ_ne hn3 x a b
    have hsymΥ := hom_trivial_logDerivForm_comm g.leviCivitaConnection
      g.isLeviCivitaConnection_leviCivitaConnection.torsion hΘ hΘ_ne x b a
    have hnorm : Υ x (g.sharp x (Υ x)) = g x (g.sharp x (Υ x)) (g.sharp x (Υ x)) := by
      simpa only [ContinuousLinearMap.coe_coe] using
        (g.apply_sharp_apply x (Υ x) (g.sharp x (Υ x))).symm
    dsimp only [g, Υ] at hP hsymΥ ⊢
    rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      ContinuousLinearMap.toBilinForm_apply, smul_eq_mul, goverNurowskiPreBilin_apply,
      goverNurowskiPreBilin_apply, hhom_scale a b, hΛ_ev.self_of_nhds,
      conformalTransitionTensor_apply]
    simp only [Pi.sub_apply, _root_.sub_apply, map_sub, map_add, map_smul, smul_eq_mul, hnorm]
    rw [hsymΥ] at hP
    linear_combination -hP
  have hmetric : (g x).toBilinForm = (Θ x ^ 2) • (g₀ x).toBilinForm := by
    ext a b; exact g₀.conformalScaleNeZero_apply Θ hΘ hΘ_ne x a b
  have hn0 : (Module.finrank ℝ (TangentSpace I x) : ℝ) ≠ 0 := by
    rw [TauCeti.finrank_tangentSpace, hdim]; norm_num
  have hnd' : ((Θ x ^ 2) • (g₀ x).toBilinForm).Nondegenerate := hmetric ▸ g.nondegenerate x
  have htf_eq : (g₀ x).toBilinForm.traceFreePart (g₀.nondegenerate x) (g₀.goverNurowskiPreBilin x) =
      (g x).toBilinForm.traceFreePart (g.nondegenerate x) (g₀.goverNurowskiPreBilin x) := by
    simpa only [hmetric] using (LinearMap.BilinForm.traceFreePart_smul_metric (g₀ x).toBilinForm
      (g₀.nondegenerate x) hΘ2 (hnd' := hnd') (g₀.goverNurowskiPreBilin x)).symm
  rw [g₀.goverNurowskiTensor_def, g.goverNurowskiTensor_def, htf_eq, hpre,
    LinearMap.BilinForm.traceFreePart_add, LinearMap.BilinForm.traceFreePart_smul,
    LinearMap.BilinForm.traceFreePart_self _ _ hn0, smul_zero, add_zero]

end GoverNurowski

/-! ### 4. Gover–Nurowski Local Characterization Theorem -/

section GoverNurowskiCharacterization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- A smooth metric `g` on `M` **is locally conformal to an Einstein metric at `x`** if `g|_U =
Θ^2 g₀` on an open neighborhood `U` of `x` for some Einstein metric `g₀` and smooth `Θ ≠ 0`. -/
def IsLocallyConformalToEinsteinAt
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) : Prop :=
  ∃ (U : Opens M) (_ : x ∈ U) (g₀ : ContMDiffNondegenerateMetric (I := I) (M := U))
    (Θ : U → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ y : U, Θ y ≠ 0),
    g₀.IsEinstein ∧ g.restrictOpenTangentSpace U = g₀.conformalScaleNeZero Θ hΘ hΘ_ne

theorem isLocallyConformalToEinsteinAt_def
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    g.IsLocallyConformalToEinsteinAt x ↔
      ∃ (U : Opens M) (_ : x ∈ U) (g₀ : ContMDiffNondegenerateMetric (I := I) (M := U))
        (Θ : U → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ y : U, Θ y ≠ 0),
        g₀.IsEinstein ∧ g.restrictOpenTangentSpace U = g₀.conformalScaleNeZero Θ hΘ hΘ_ne := by
  rfl

@[simp, grind =] theorem isLocallyConformalToEinsteinAt_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    g.IsLocallyConformalToEinsteinAt x ↔
      ∃ (U : Opens M) (_ : x ∈ U) (g₀ : ContMDiffNondegenerateMetric (I := I) (M := U))
        (Θ : U → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ y : U, Θ y ≠ 0),
        g₀.IsEinstein ∧ g.restrictOpenTangentSpace U = g₀.conformalScaleNeZero Θ hΘ hΘ_ne := by
  rfl

/-- A smooth metric `g` on `M` **is locally conformal to Einstein** if it is locally conformal to
an Einstein metric at every point `x ∈ M`. -/
def IsLocallyConformalToEinstein (g : ContMDiffNondegenerateMetric (I := I) (M := M)) : Prop :=
  ∀ x : M, g.IsLocallyConformalToEinsteinAt x

theorem isLocallyConformalToEinstein_def
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    g.IsLocallyConformalToEinstein ↔ ∀ x : M, g.IsLocallyConformalToEinsteinAt x := by rfl

@[simp, grind =] theorem isLocallyConformalToEinstein_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    g.IsLocallyConformalToEinstein ↔ ∀ x : M, g.IsLocallyConformalToEinsteinAt x := by rfl

/-- Every Einstein pseudo-Riemannian metric is locally conformal to Einstein. -/
theorem IsEinstein.isLocallyConformalToEinstein
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (hg : g.IsEinstein) :
    g.IsLocallyConformalToEinstein := fun _ ↦
  ⟨⊤, trivial, g.restrictOpenTangentSpace ⊤, fun _ ↦ 1, contMDiff_const, fun _ ↦ one_ne_zero,
    hg.restrictOpenTangentSpace ⊤, (g.restrictOpenTangentSpace ⊤).conformalScaleNeZero_one.symm⟩

private lemma exists_mvfderiv_eq_of_hom_trivial_comm
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)} (ht : cov.torsion = 0)
    {α : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hα : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (α x)))
    {x₀ : M}
    (hcomm : ∀ᶠ y in 𝓝 x₀, ∀ a b : TangentSpace I y,
      cov.hom (CovariantDerivative.trivial ℝ) α y a b =
        cov.hom (CovariantDerivative.trivial ℝ) α y b a) :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ ∀ᶠ y in 𝓝 x₀, mvfderiv I f y = α y := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let φ : TauCeti.RoughForm I M ℝ 1 := fun y ↦
    ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) ℝ (0 : Fin 1) (α y)
  have hφ : TauCeti.IsSmoothForm I (⊤ : ℕ∞) φ :=
    TauCeti.isSmoothForm_ofSubsingleton_iff.mpr hα
  have hclosed : ∀ᶠ y in 𝓝 x₀, TauCeti.mextDeriv φ y = 0 := by
    refine hcomm.mono fun y hy ↦ ?_
    ext v
    have hv : v = ![v 0, v 1] := funext fun i ↦ by fin_cases i <;> rfl
    change (TauCeti.mextDeriv φ y) v = 0; rw [hv]
    obtain ⟨V, hV, hVy⟩ := exists_contMDiff_section_eq I E ∞ (v 0)
    obtain ⟨W, hW, hWy⟩ := exists_contMDiff_section_eq I E ∞ (v 1)
    have hVy' : MDiffAt (T% V) y := (hV y).mdifferentiableAt (by simp)
    have hWy' : MDiffAt (T% W) y := (hW y).mdifferentiableAt (by simp)
    have hαy : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
        (fun z ↦ TotalSpace.mk' (E →L[ℝ] ℝ) z (α z)) y := (hα y).mdifferentiableAt (by simp)
    have hφy := TauCeti.mdifferentiableAt_ofSubsingleton_iff.mpr hαy
    rw [← hVy, ← hWy, TauCeti.mextDeriv_apply_one hφy hVy' hWy']
    have hev1 : (fun z ↦ φ z ![W z]) = fun z ↦ α z (W z) := rfl
    have hev2 : (fun z ↦ φ z ![V z]) = fun z ↦ α z (V z) := rfl
    have hev3 : φ y ![mlieBracket I V W y] = α y (mlieBracket I V W y) := rfl
    rw [hev1, hev2, hev3, ← (cov.torsion_eq_zero_iff.mp ht) hVy' hWy', map_sub]
    have hh1 := cov.hom_apply (CovariantDerivative.trivial ℝ) hαy hWy' (V y)
    have hh2 := cov.hom_apply (CovariantDerivative.trivial ℝ) hαy hVy' (W y)
    rw [CovariantDerivative.trivial_apply] at hh1 hh2
    have hsym := hy (V y) (W y); linarith
  obtain ⟨W_nhds, hW_mem, ψ, hψ, hdψ⟩ :=
    TauCeti.exists_mextDeriv_eq_nhds (r := (⊤ : ℕ∞)) le_top hφ hclosed
  rw [TauCeti.RoughForm.eq_ofFunction ψ] at hψ hdψ
  refine ⟨fun y ↦ ψ y 0, TauCeti.isSmoothForm_ofFunction_iff.mp hψ,
    Filter.mem_of_superset hW_mem fun y hy ↦ ?_⟩
  ext u
  simpa only [TauCeti.mextDeriv_ofFunction, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
    Matrix.cons_val_zero, φ] using congrArg (fun A ↦ A ![u]) (hdψ y hy)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
private lemma exists_preconnected_opens_subset (I : ModelWithCorners ℝ E H)
    {x₀ : M} {W : Set M} (hW : W ∈ 𝓝 x₀) :
    ∃ U : Opens M, x₀ ∈ U ∧ (U : Set M) ⊆ W ∧ IsPreconnected (U : Set M) := by
  have hrange : (extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' W ∈
      𝓝[Set.range I] extChartAt I x₀ x₀ := by
    refine Filter.inter_mem (extChartAt_target_mem_nhdsWithin x₀) ?_
    have hmap := hW; rw [← map_extChartAt_symm_nhdsWithin_range (I := I) x₀] at hmap; exact hmap
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hrange
  let B : Set E := Metric.ball (extChartAt I x₀ x₀) ε ∩ Set.range I
  let U : Opens M :=
    ⟨(extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' Metric.ball (extChartAt I x₀ x₀) ε,
      isOpen_extChartAt_preimage' x₀ Metric.isOpen_ball⟩
  have hU_eq : (U : Set M) = (extChartAt I x₀).symm '' B := by
    ext y
    refine ⟨fun ⟨hys, hyb⟩ ↦ ⟨extChartAt I x₀ y,
      ⟨hyb, extChartAt_target_subset_range x₀ ((extChartAt I x₀).map_source hys)⟩,
      (extChartAt I x₀).left_inv hys⟩, ?_⟩
    rintro ⟨z, hzB, rfl⟩
    have hzt := (hsub hzB).1
    exact ⟨(extChartAt I x₀).map_target hzt, by
      simpa only [Set.mem_preimage, (extChartAt I x₀).right_inv hzt] using hzB.1⟩
  refine ⟨U, ⟨mem_extChartAt_source x₀, Metric.mem_ball_self hε⟩, ?_, ?_⟩
  · rw [hU_eq]; rintro _ ⟨z, hzB, rfl⟩; exact (hsub hzB).2
  · rw [hU_eq]
    exact (((convex_ball _ _).inter I.convex_range).isPreconnected).image _
      ((continuousOn_extChartAt_symm x₀).mono fun z hz ↦ (hsub hz).1)

/-- **Gover–Nurowski theorem (local germ form)**: on any 4-dimensional smooth Hausdorff
pseudo-Riemannian manifold `(M, g)` with `g.weylScalar x₀ ≠ 0`, `g` is locally conformal to an
Einstein metric at `x₀` if and only if `g.goverNurowskiTensor` vanishes on a neighborhood of `x₀`.
-/
theorem isLocallyConformalToEinsteinAt_iff_eventually_goverNurowskiTensor_eq_zero
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hdim : Module.finrank ℝ E = 4) {x₀ : M} (hW : g.weylScalar x₀ ≠ 0) :
    g.IsLocallyConformalToEinsteinAt x₀ ↔ ∀ᶠ y in 𝓝 x₀, g.goverNurowskiTensor y = 0 := by
  refine ⟨fun ⟨U, hx₀U, g₀, Θ, hΘ, hΘ_ne, hEin, hgU⟩ ↦ ?_, fun hE_ev ↦ ?_⟩
  · have hopen : IsOpen ((U : Set M) ∩ {y : M | g.weylScalar y ≠ 0}) :=
      U.isOpen.inter (isOpen_ne_fun g.continuous_weylScalar continuous_const)
    refine eventually_of_mem (hopen.mem_nhds ⟨hx₀U, hW⟩) fun y ⟨hyU, hyW⟩ ↦ ?_
    let y' : U := ⟨y, hyU⟩
    let τ := tangentSpaceOpenEquiv (I := I) y'
    have hgUW : (g.restrictOpenTangentSpace U).weylScalar y' ≠ 0 := by
      rw [weylScalar_restrictOpenTangentSpace]; exact hyW
    have hg₀W : g₀.weylScalar y' ≠ 0 := by
      rw [g₀.weylScalar_conformalScaleNeZero Θ hΘ hΘ_ne (by omega) y', ← hgU]
      exact mul_ne_zero (pow_ne_zero 4 (hΘ_ne y')) hgUW
    have htenU : (g.restrictOpenTangentSpace U).goverNurowskiTensor y' = 0 := by
      rw [hgU, ← g₀.goverNurowskiTensor_conformalScaleNeZero hdim Θ hΘ hΘ_ne hg₀W]
      exact hEin.goverNurowskiTensor_eq_zero (by omega) y'
    ext a b
    simpa only [goverNurowskiTensor_restrictOpenTangentSpace, τ,
      ContinuousLinearEquiv.apply_symm_apply, LinearMap.zero_apply] using
      congr($htenU (τ.symm a) (τ.symm b))
  · have hW_open : IsOpen {y : M | g.weylScalar y ≠ 0} :=
      isOpen_ne_fun g.continuous_weylScalar continuous_const
    obtain ⟨χ, -, hχ_sub⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x₀).mem_iff.mp
      (hW_open.mem_nhds hW)
    let α : (y : M) → TangentSpace I y →L[ℝ] ℝ := fun y ↦ χ y • g.goverNurowskiForm y
    have hα_smooth : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y (α y)) := fun y ↦ by
      by_cases hyW : g.weylScalar y ≠ 0
      · exact (χ.contMDiff y).smul_section (g.contMDiffAt_goverNurowskiForm hyW)
      · have hy_not : y ∉ tsupport χ := fun hts ↦ hyW (hχ_sub hts)
        have hzero : (fun z ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
            (E := fun w ↦ TangentSpace I w →L[ℝ] ℝ) z (α z)) =ᶠ[𝓝 y]
            fun z ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
              (E := fun w ↦ TangentSpace I w →L[ℝ] ℝ) z 0 := by
          filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hy_not] with z hz
          dsimp only [α]; rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]
        have h0_smooth : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
            (fun z : M ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
              (E := fun w ↦ TangentSpace I w →L[ℝ] ℝ) z 0) y := by
          rw [contMDiffAt_hom_bundle]
          exact ⟨contMDiffAt_id,
            (contMDiffAt_const (c := (0 : E →L[ℝ] ℝ))).congr_of_eventuallyEq
              (Eventually.of_forall fun _ ↦ by simp [ContinuousLinearMap.inCoordinates])⟩
        exact h0_smooth.congr_of_eventuallyEq hzero
    have hα_eq_nhds : ∀ᶠ y in 𝓝 x₀, α y = g.goverNurowskiForm y :=
      χ.eventuallyEq_one.mono fun y hy ↦ by dsimp only [α]; rw [hy, Pi.one_apply, one_smul]
    have hlc := g.isLeviCivitaConnection_leviCivitaConnection
    have hcomm : ∀ᶠ y in 𝓝 x₀, ∀ a b : TangentSpace I y,
        g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) α y a b =
          g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) α y b a := by
      filter_upwards [hα_eq_nhds.eventually_nhds, hE_ev] with y hy_nhds hyE a b
      rw [hom_congr_of_eventuallyEq (cov := g.leviCivitaConnection) hy_nhds]
      have hskew := LinearMap.BilinForm.traceFreePart_sub_swap (g.symm y) (g.nondegenerate y)
        (g.goverNurowskiPreBilin y) a b
      simp only [← goverNurowskiTensor_def, hyE, LinearMap.zero_apply, sub_self] at hskew
      have hsymP := hlc.isMetricCompatible.schoutenTensor_comm hlc.torsion y a b
      simp only [goverNurowskiPreBilin_apply] at hskew; linarith
    obtain ⟨f, hf, hdf⟩ := exists_mvfderiv_eq_of_hom_trivial_comm hlc.torsion hα_smooth hcomm
    have hgood : {y : M | mvfderiv I f y = g.goverNurowskiForm y ∧
        g.weylScalar y ≠ 0 ∧ g.goverNurowskiTensor y = 0} ∈ 𝓝 x₀ := by
      filter_upwards [hdf, hα_eq_nhds, hW_open.mem_nhds hW, hE_ev] with y hfy hαy hyW hyE
      exact ⟨hfy.trans hαy, hyW, hyE⟩
    obtain ⟨U, hx₀U, hU_sub, hU_pre⟩ := exists_preconnected_opens_subset I hgood
    let _ : PreconnectedSpace U := Subtype.preconnectedSpace hU_pre
    have _ : Nonempty U := ⟨⟨x₀, hx₀U⟩⟩
    let fU : U → ℝ := f ∘ (Subtype.val : U → M)
    have hfU : ContMDiff I 𝓘(ℝ) ∞ fU := hf.comp contMDiff_subtypeVal
    let Θ : U → ℝ := fun y ↦ Real.exp (fU y)
    have hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ := Real.contDiff_exp.comp_contMDiff hfU
    have hΘ_ne : ∀ y : U, Θ y ≠ 0 := fun y ↦ Real.exp_ne_zero (fU y)
    let gU := g.restrictOpenTangentSpace U
    let g₀ := gU.conformalScaleNeZero (fun y ↦ (Θ y)⁻¹) (hΘ.inv₀ hΘ_ne)
      (fun y ↦ inv_ne_zero (hΘ_ne y))
    have hgU : gU = g₀.conformalScaleNeZero Θ hΘ hΘ_ne := by
      ext y u v
      simp only [g₀, conformalScaleNeZero_apply, inv_pow,
        mul_inv_cancel_left₀ (pow_ne_zero 2 (hΘ_ne y))]
    have hlog_eq (y : U) : logDerivForm (I := I) Θ y = gU.goverNurowskiForm y := by
      rw [logDerivForm_eq_mvfderiv_log ((hΘ y).mdifferentiableAt (by simp)) (hΘ_ne y),
        (show (fun z : U ↦ Real.log (Θ z)) = fU from funext fun z ↦ Real.log_exp (fU z))]
      ext v
      have hsub_mdiff : MDifferentiableAt I I (Subtype.val : U → M) y :=
        ((contMDiff_subtypeVal : ContMDiff I I ∞ (Subtype.val : U → M)) y).mdifferentiableAt
          (by simp)
      have hmc := mvfderiv_comp y ((hf (y : M)).mdifferentiableAt (by simp)) hsub_mdiff
      have hfy := (hU_sub y.property).1
      simpa only [fU, gU, ContinuousLinearMap.comp_apply, mfderiv_subtype_val,
        ContinuousLinearEquiv.coe_coe, hfy, goverNurowskiForm_restrictOpenTangentSpace] using
        congr($hmc v)
    have hg₀W (y : U) : g₀.weylScalar y ≠ 0 := by
      have hgUW : gU.weylScalar y ≠ 0 := by
        rw [weylScalar_restrictOpenTangentSpace]; exact (hU_sub y.property).2.1
      have hWs := g₀.weylScalar_conformalScaleNeZero Θ hΘ hΘ_ne (by omega) y
      rw [← hgU] at hWs; rw [hWs]
      exact mul_ne_zero (pow_ne_zero 4 (hΘ_ne y)) hgUW
    have hform₀ : g₀.goverNurowskiForm = 0 := funext fun y ↦ by
      have hlaw := g₀.goverNurowskiForm_conformalScaleNeZero hdim Θ hΘ hΘ_ne (hg₀W y)
      rw [← hgU, hlog_eq y, sub_self] at hlaw; exact hlaw
    have hhom₀ (y : U) :
        g₀.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) g₀.goverNurowskiForm y = 0 := by
      rw [hform₀]
      exact (g₀.leviCivitaConnection.hom
        (CovariantDerivative.trivial ℝ)).isCovariantDerivativeOnUniv.zero trivial
    have htf_ric (y : U) :
        (g₀ y).toBilinForm.traceFreePart (g₀.nondegenerate y)
          (g₀.leviCivitaConnection.ricciTensor y) = 0 := by
      have hten₀ : g₀.goverNurowskiTensor y = 0 := by
        rw [g₀.goverNurowskiTensor_conformalScaleNeZero hdim Θ hΘ hΘ_ne (hg₀W y), ← hgU]
        ext a b
        have hyE := (hU_sub y.property).2.2
        simp only [gU, goverNurowskiTensor_restrictOpenTangentSpace, hyE, LinearMap.zero_apply]
      have hpre₀ : g₀.goverNurowskiPreBilin y = g₀.schoutenTensor g₀.leviCivitaConnection y := by
        ext a b; simp [goverNurowskiPreBilin_apply, congrFun hform₀ y, hhom₀ y]
      rw [g₀.goverNurowskiTensor_def, hpre₀,
        g₀.traceFreePart_schoutenTensor g₀.leviCivitaConnection (by omega) y, hdim] at hten₀
      exact (smul_eq_zero.mp hten₀).resolve_left (by norm_num)
    have hEin₀ : g₀.IsEinstein := by
      rw [g₀.isEinstein_iff_exists_fun (by omega)]
      refine ⟨fun y ↦ (g₀ y).toBilinForm.metricTrace (g₀.nondegenerate y)
        (g₀.leviCivitaConnection.ricciTensor y) / 4, fun y ↦ ?_⟩
      have hiff := (LinearMap.BilinForm.traceFreePart_eq_zero_iff (g₀.symm y)
        (g₀.nondegenerate y) (g₀.leviCivitaConnection.ricciTensor y)).mp (htf_ric y)
      simpa only [TauCeti.finrank_tangentSpace, hdim, Nat.cast_ofNat] using hiff.2
    exact ⟨U, hx₀U, g₀, Θ, hΘ, hΘ_ne, hEin₀, hgU⟩

/-- **Gover–Nurowski characterization theorem**: on any 4-dimensional smooth Hausdorff
pseudo-Riemannian manifold `(M, g)` with nowhere-vanishing `g.weylScalar`, `g` is locally conformal
to an Einstein metric if and only if `g.goverNurowskiTensor` vanishes identically on `M`. -/
theorem isLocallyConformalToEinstein_iff_goverNurowskiTensor_eq_zero
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hdim : Module.finrank ℝ E = 4) (hW : ∀ x : M, g.weylScalar x ≠ 0) :
    g.IsLocallyConformalToEinstein ↔ ∀ x : M, g.goverNurowskiTensor x = 0 := by
  rw [isLocallyConformalToEinstein_iff]
  exact ⟨fun h x ↦ ((g.isLocallyConformalToEinsteinAt_iff_eventually_goverNurowskiTensor_eq_zero
      hdim (hW x)).mp (h x)).self_of_nhds,
    fun h x ↦ (g.isLocallyConformalToEinsteinAt_iff_eventually_goverNurowskiTensor_eq_zero
      hdim (hW x)).mpr (Eventually.of_forall h)⟩

end GoverNurowskiCharacterization

end TauCeti.Manifold.ContMDiffNondegenerateMetric

/-! ### 5. Four-Dimensional Lorentzian Product Witnesses (`AdS₂ × H²`) -/

namespace Lorentzian

open TauCeti.Manifold.ContMDiffNondegenerateMetric

/-- On `ads2H2Metric 1 1` (`AdS₂ × H²` with equal curvature scales), `weylScalar = 16 / 3`. -/
theorem weylScalar_ads2H2Metric_one_one (x : EuclideanSpace ℝ (Fin 4)) :
    (ads2H2Metric 1 1).weylScalar x = 16 / 3 := by
  rw [weylScalar_def]; exact weylQuadScalar_ads2H2Metric_one_one x

/-- On `ads2H2Metric 1 1`, `weylScalar x ≠ 0` everywhere. -/
theorem weylScalar_ads2H2Metric_one_one_ne_zero (x : EuclideanSpace ℝ (Fin 4)) :
    (ads2H2Metric 1 1).weylScalar x ≠ 0 := by rw [weylScalar_ads2H2Metric_one_one]; norm_num

/-- **Positive 4D Lorentzian witness**: `ads2H2Metric 1 1` is locally conformal to Einstein. -/
theorem isLocallyConformalToEinstein_ads2H2Metric_one_one :
    (ads2H2Metric 1 1).IsLocallyConformalToEinstein :=
  isEinstein_ads2H2Metric_one_one.isLocallyConformalToEinstein

/-- Vanishing of the Gover–Nurowski conformal Einstein tensor on `ads2H2Metric 1 1`. -/
theorem goverNurowskiTensor_ads2H2Metric_one_one (x : EuclideanSpace ℝ (Fin 4)) :
    (ads2H2Metric 1 1).goverNurowskiTensor x = 0 :=
  isEinstein_ads2H2Metric_one_one.goverNurowskiTensor_eq_zero (by simp [finrank_euclideanSpace]) x

/-- On `ads2H2Metric 2 1` (`AdS₂ × H²` with unequal curvature scales), `weylScalar = 100 / 3`. -/
theorem weylScalar_ads2H2Metric_two_one (x : EuclideanSpace ℝ (Fin 4)) :
    (ads2H2Metric 2 1).weylScalar x = 100 / 3 := by
  rw [weylScalar_def]; exact weylQuadScalar_ads2H2Metric_two_one x

/-- On `ads2H2Metric 2 1`, `weylScalar x ≠ 0` everywhere. -/
theorem weylScalar_ads2H2Metric_two_one_ne_zero (x : EuclideanSpace ℝ (Fin 4)) :
    (ads2H2Metric 2 1).weylScalar x ≠ 0 := by rw [weylScalar_ads2H2Metric_two_one]; norm_num

/-- On `ads2H2Metric 2 1`, `goverNurowskiTensor x ≠ 0` at every `x` despite `cottonTensor = 0`. -/
theorem goverNurowskiTensor_ads2H2Metric_two_one_ne_zero (x : EuclideanSpace ℝ (Fin 4)) :
    (ads2H2Metric 2 1).goverNurowskiTensor x ≠ 0 := by
  let g := ads2H2Metric 2 1
  have hform : g.goverNurowskiForm = 0 := funext fun y ↦
    g.goverNurowskiForm_eq_zero_of_cottonTensor_eq_zero (cottonTensor_ads2H2Metric_eq_zero 2 1 y)
  have hhom : g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) g.goverNurowskiForm x =
      0 := by
    rw [hform]; exact (g.leviCivitaConnection.hom
      (CovariantDerivative.trivial ℝ)).isCovariantDerivativeOnUniv.zero trivial
  have hpre : g.goverNurowskiPreBilin x = g.schoutenTensor g.leviCivitaConnection x := by
    ext a b; simp [goverNurowskiPreBilin_apply, congrFun hform x, hhom]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := by simp [finrank_euclideanSpace]
  have hn0 : (Module.finrank ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) : ℝ) ≠ 0 := by
    rw [TauCeti.finrank_tangentSpace, hdim]; norm_num
  have htf : (g x).toBilinForm.traceFreePart (g.nondegenerate x)
        (g.schoutenTensor g.leviCivitaConnection x) = (1 / 2 : ℝ) •
      (g x).toBilinForm.traceFreePart (g.nondegenerate x)
        (g.leviCivitaConnection.ricciTensor x) := by
    rw [schoutenTensor_def, LinearMap.BilinForm.traceFreePart_smul,
      LinearMap.BilinForm.traceFreePart_sub, LinearMap.BilinForm.traceFreePart_smul,
      LinearMap.BilinForm.traceFreePart_self _ _ hn0, smul_zero, sub_zero,
      TauCeti.finrank_tangentSpace, hdim]; norm_num
  rw [g.goverNurowskiTensor_def, hpre, htf]
  exact smul_ne_zero (by norm_num) (traceFreePart_ricci_ads2H2Metric_two_one_ne_zero x)

/-- **Sharp negative 4D Lorentzian witness**: `ads2H2Metric 2 1` is Cotton-flat with
`weylScalar = 100 / 3 ≠ 0`, yet is not locally conformal to any Einstein metric. -/
theorem not_isLocallyConformalToEinstein_ads2H2Metric_two_one :
    ¬ (ads2H2Metric 2 1).IsLocallyConformalToEinstein := by
  rw [(ads2H2Metric 2 1).isLocallyConformalToEinstein_iff_goverNurowskiTensor_eq_zero
    (by simp [finrank_euclideanSpace]) weylScalar_ads2H2Metric_two_one_ne_zero]
  exact fun h ↦ goverNurowskiTensor_ads2H2Metric_two_one_ne_zero 0 (h 0)

end Lorentzian

end
